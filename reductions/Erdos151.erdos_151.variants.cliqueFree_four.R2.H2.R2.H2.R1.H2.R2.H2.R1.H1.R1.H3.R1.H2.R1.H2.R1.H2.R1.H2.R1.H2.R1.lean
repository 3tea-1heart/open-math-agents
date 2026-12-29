import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Erdős 151, Four-Clique-Free Variant: Pure-Triangle Closure of `H(n) = 25, 26`, Tight Windows for `H(n) = 27, 28`, Universal `4 n^2 + 6 t(G) ≤ n (H + 1)^2` (`0.229 H^2`), and Shearer's `H^2 / log H` Bound for All `H(n) ≥ 29`

Closes **100% of pure-triangle `H(n) = 25` and `H(n) = 26`**, narrows `H(n) = 27` to the
5-order window `172 ≤ n ≤ 176`, narrows `H(n) = 28` to the 9-order window `181 ≤ n ≤ 189`,
and strengthens ALL `29 ≤ Erdos151.H n` below `0.25 H^2` to **`0.229 H^2`** (via a new
degree-variance global triangle bound + KNS `27/7/6`) and asymptotically to **`H^2 / log H`**
(via a self-contained formalization of Shearer's 1983 theorem):

1. **Universal Degree-Variance and Global Triangle Bound (`LocalDegreeVariance`)**:
   Extending `@Brian-Otten`'s `FirstCharge`/`SecondCharge` charging (PR #378027) and its
   parametric generalization in PR #396664 by retaining `∑_{y ∈ N(v)} deg(y)` instead of
   bounding `deg(y) ≤ H - 1` yields `4 n + H deg(v) + T(v) ≤ H^2 + 3 H + ∑_{y ∈ N(v)} deg(y)`
   for every vertex `v`. Summing over all `v` proves:
   - `4 n^2 + ∑ v, deg(v) * (H - deg(v)) + 6 * |G.cliqueFinset 3| ≤ n * (H^2 + 3 H)`.
   Combined with `B := H^2 + 3 H - 4 n ≥ 2 H - 2` (equivalent to `4 n ≤ H^2 + H + 2`) and the
   exact factorization `2 (H - 2) (B - H + 1) - (H - 1) (B - 2) = (H - 3) (B - 2 H + 2) ≥ 0`,
   summing the pointwise bound `(H - 1) T(v) ≤ (B - (H - 1)) deg(v) (H - deg(v))` yields:
   - `4 n^2 + 6 * |G.cliqueFinset 3| ≤ n * (H + 1)^2` for ALL `H ≥ 25`.
   Plugging into KNS `27/7/6` at `m₀ = 2 H` (justified via `C_5`-blowup `2 H ≤ n`) gives the
   permanent subtraction-free universal polynomial bound beating `0.25 H^2` down to `0.229 H^2`
   (in particular `n ≤ 152` at `H = 25`, `n ≤ 164` at `H = 26`, `n ≤ 176` at `H = 27`, and
   `n ≤ 189` at `H = 28`).

2. **Parametric 3-Side Ramsey Construction (`Ramsey3Side`)**:
   Generalizing `@huurou`'s 150-vertex `(H_25 ⊔ H_25) × Fin 3` proof of `R(3, 24) ≥ 151`
   (commit `dfb33eb`, inspired by the 150-vertex circulant of Coniglio–Furini–Ljubić–San
   Segundo–Thüerauf–Traversi) by adding a third side `H_2` on `m` vertices with a star-proper
   5-coloring and `α(H_2) ≤ a_2` reuses the exact same 30-vertex `auxCheck` to prove
   `Erdos151.H ((50 + m) * 3) ≤ 23 + a_2`:
   - `H_2 = K_2`: `R(3, 25) ≥ 157` (closes 100% of `H = 25`, since `n ≤ 152`);
   - `H_2 = C_5`: `R(3, 26) ≥ 166` (closes 100% of `H = 26`, since `n ≤ 164`);
   - `H_2 = C_5 ⊔ K_2`: `R(3, 27) ≥ 172` (restricts `H = 27` to `172 ≤ n ≤ 176`);
   - `H_2 = C_5 ⊔ C_5`: `R(3, 28) ≥ 181` (restricts `H = 28` to `181 ≤ n ≤ 189`).

3. **Shearer's 1983 Bound (`Shearer1983`)**:
   Self-contained proof of `α(G) ≥ n · f(d̄)` where `f(x) = (x log x - x + 1) / (x - 1)^2`,
   yielding `n * (H * Real.log H - H + 1) ≤ H * (H - 1)^2` for ALL `H ≥ 25`, improving the
   universal bound to `(1 + o(1)) H^2 / log H` (beating `0.229 H^2` for all `H ≥ 200`).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

section

/- ============================================================================
   Part 1: Parametric 3-Side Ramsey Construction `Ramsey3Side` + `C_5`-blowup
   ============================================================================ -/
namespace Ramsey3Side

open Finset SimpleGraph
open scoped BigOperators Classical

private def nextColor (z : Fin 3) : Fin 3 := ⟨(z.val + 1) % 3, by omega⟩

private theorem nextColor_inj : Function.Injective nextColor := by
  intro a b h
  have he := congrArg Fin.val h
  simp only [nextColor] at he
  apply Fin.ext
  omega

private def near (a b : Fin 25) : Prop :=
  let d := (b.val + 25 - a.val) % 25
  d = 1 ∨ d = 7 ∨ d = 18 ∨ d = 24

private theorem near_symm {a b : Fin 25} (h : near a b) : near b a := by
  unfold near at *
  have ha := a.isLt
  have hb := b.isLt
  rcases h with h | h | h | h
  · right; right; right; omega
  · right; right; left; omega
  · right; left; omega
  · left; omega

private theorem near_residue_ne {a b : Fin 25} (h : near a b) : a.val % 5 ≠ b.val % 5 := by
  unfold near at h
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem near_unique {a b c : Fin 25} (hab : near a b) (hac : near a c)
    (hbc : b.val % 5 = c.val % 5) : b = c := by
  unfold near at *
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply Fin.ext
  omega

private theorem near_triangle {a b c : Fin 25} (hab : near a b) (hac : near a c)
    (hbc : near b c) : False := by
  unfold near at *
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private def auxLink (a b : Nat) : Bool :=
  bif Nat.blt a 25 then
    bif Nat.blt b 25 then
      let d := Nat.mod (Nat.sub (Nat.add b 25) a) 25
      Nat.beq d 1 || Nat.beq d 7 || Nat.beq d 18 || Nat.beq d 24
    else Nat.beq b (25 + (a % 5))
  else
    Nat.blt b 25 && Nat.beq a (25 + (b % 5))

private def auxAdj (a b : Fin 30) : Bool := auxLink a.val b.val

private def auxCheck : Nat → List (Fin 30) → Nat → Bool
  | 0, xs, k => Nat.blt xs.length k
  | _ + 1, [], k => Nat.blt 0 k
  | r + 1, a :: xs, k =>
    Nat.blt (xs.length + 1) k ||
      (Nat.blt 0 k && auxCheck r xs k &&
       auxCheck r (xs.filter fun b => !(auxAdj a b)) (k - 1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem auxCheck_ok : auxCheck 30 (List.finRange 30) 10 = true := by
  decide +kernel

private theorem auxCheck_bound (sel : Fin 30 → Bool)
    (hi : ∀ a b, sel a = true → sel b = true → auxAdj a b = false)
    (r : Nat) (xs : List (Fin 30)) (k : Nat)
    (hc : auxCheck r xs k = true) :
    (xs.filter sel).length < k := by
  induction r generalizing xs k with
  | zero =>
    simp only [auxCheck, Nat.blt_eq] at hc
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hc
  | succ r ih =>
    cases xs with
    | nil =>
      simp only [auxCheck, Nat.blt_eq] at hc
      exact hc
    | cons a xs =>
      simp only [auxCheck, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at hc
      rcases hc with hc | ⟨⟨hk, hs⟩, ht⟩
      · exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hc
      cases ha : sel a with
      | false =>
        simpa only [List.filter_cons, ha, Bool.false_eq_true, if_false] using ih xs k hs
      | true =>
        have hh : (xs.filter fun b => !(auxAdj a b)).filter sel = xs.filter sel := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro b _
          cases hb : sel b with
          | false => rfl
          | true => simp only [hi a b ha hb, Bool.not_false, Bool.and_self]
        have hb := ih _ _ ht
        rw [hh] at hb
        simp only [List.filter_cons, ha, if_true, List.length_cons]
        omega

private theorem auxLoop (a : Fin 30) : auxAdj a a = false := by
  have h : ∀ b : Fin 30, auxAdj b b = false := by decide +kernel
  exact h a

private theorem auxBound (s : Finset (Fin 30))
    (hind : (s : Set (Fin 30)).Pairwise (fun a b => auxAdj a b = false)) :
    s.card ≤ 9 := by
  let sel : Fin 30 → Bool := fun a => decide (a ∈ s)
  have hi (a b : Fin 30) (ha : sel a = true) (hb : sel b = true) : auxAdj a b = false := by
    by_cases he : a = b
    · subst b
      exact auxLoop a
    exact hind (show a ∈ s from of_decide_eq_true ha)
      (show b ∈ s from of_decide_eq_true hb) he
  have ht := auxCheck_bound sel hi _ _ _ auxCheck_ok
  have hs : s = ((List.finRange 30).filter sel).toFinset := by
    ext a
    simp [sel]
  rw [hs]
  exact Nat.le_trans (List.toFinset_card_le _) (Nat.le_of_lt_succ ht)

private def colTag (j : Fin 25) : Fin 30 := ⟨j.val, by omega⟩
private def padTag (c : Fin 5) : Fin 30 := ⟨25 + c.val, by omega⟩

private instance (a b : Fin 25) : Decidable (near a b) := by unfold near; infer_instance

private theorem aux_columns : ∀ a b : Fin 25,
    auxAdj (colTag a) (colTag b) = false ↔ ¬ near a b := by decide +kernel

private theorem aux_column_pad : ∀ (j : Fin 25) (c : Fin 5),
    auxAdj (colTag j) (padTag c) = false ↔ j.val % 5 ≠ c.val := by decide +kernel

private theorem aux_pad_column : ∀ (j : Fin 25) (c : Fin 5),
    auxAdj (padTag c) (colTag j) = false ↔ j.val % 5 ≠ c.val := by decide +kernel

private theorem aux_pads : ∀ a b : Fin 5, auxAdj (padTag a) (padTag b) = false := by
  decide +kernel

-- Parametric 3-side construction on `Fin (50 + m) × Fin 3`
private def sideOf {m : ℕ} (a : Fin (50 + m)) : Fin 3 :=
  if a.val < 25 then 0 else if a.val < 50 then 1 else 2

private lemma sideOf_eq_zero {m : ℕ} {a : Fin (50 + m)} (h : sideOf a = 0) : a.val < 25 := by
  unfold sideOf at h
  split_ifs at h with h1 h2
  · exact h1
  · exact ((by decide : (1 : Fin 3) ≠ 0) h).elim
  · exact ((by decide : (2 : Fin 3) ≠ 0) h).elim

private lemma sideOf_eq_one {m : ℕ} {a : Fin (50 + m)} (h : sideOf a = 1) : 25 ≤ a.val ∧ a.val < 50 := by
  unfold sideOf at h
  split_ifs at h with h1 h2
  · exact ((by decide : (0 : Fin 3) ≠ 1) h).elim
  · exact ⟨by omega, h2⟩
  · exact ((by decide : (2 : Fin 3) ≠ 1) h).elim

private lemma sideOf_eq_two {m : ℕ} {a : Fin (50 + m)} (h : sideOf a = 2) : 50 ≤ a.val := by
  unfold sideOf at h
  split_ifs at h with h1 h2
  · exact ((by decide : (0 : Fin 3) ≠ 2) h).elim
  · exact ((by decide : (1 : Fin 3) ≠ 2) h).elim
  · omega

private def colOf {m : ℕ} (a : Fin (50 + m)) : Fin 25 :=
  ⟨a.val % 25, by omega⟩

private def resOf {m : ℕ} (res2 : Fin m → Fin 5) (a : Fin (50 + m)) : Fin 5 :=
  if h : a.val < 50 then ⟨a.val % 5, by omega⟩ else res2 ⟨a.val - 50, by omega⟩

private def outer3 {m : ℕ} (H2 : SimpleGraph (Fin m)) (x y : Fin (50 + m) × Fin 3) : Prop :=
  (x.1.val < 25 ∧ y.1.val < 25 ∧ near (colOf x.1) (colOf y.1)) ∨
  (25 ≤ x.1.val ∧ x.1.val < 50 ∧ 25 ≤ y.1.val ∧ y.1.val < 50 ∧ near (colOf x.1) (colOf y.1)) ∨
  (∃ (hx : 50 ≤ x.1.val) (hy : 50 ≤ y.1.val),
    H2.Adj ⟨x.1.val - 50, by omega⟩ ⟨y.1.val - 50, by omega⟩)

private def forward3 {m : ℕ} (x y : Fin (50 + m) × Fin 3) : Prop :=
  x.1 < y.1 ∧ nextColor x.2 = y.2

private def inner3 {m : ℕ} (res2 : Fin m → Fin 5) (x y : Fin (50 + m) × Fin 3) : Prop :=
  resOf res2 x.1 = resOf res2 y.1 ∧ (forward3 x y ∨ forward3 y x)

private theorem outer3_symm {m : ℕ} {H2 : SimpleGraph (Fin m)} {x y : Fin (50 + m) × Fin 3}
    (h : outer3 H2 x y) : outer3 H2 y x := by
  rcases h with ⟨h1, h2, hn⟩ | ⟨h1, h2, h3, h4, hn⟩ | ⟨hx, hy, hadj⟩
  · exact Or.inl ⟨h2, h1, near_symm hn⟩
  · exact Or.inr (Or.inl ⟨h3, h4, h1, h2, near_symm hn⟩)
  · exact Or.inr (Or.inr ⟨hy, hx, hadj.symm⟩)

private theorem outer3_res_ne {m : ℕ} {H2 : SimpleGraph (Fin m)} {res2 : Fin m → Fin 5}
    (hprop : ∀ u v, H2.Adj u v → res2 u ≠ res2 v)
    {x y : Fin (50 + m) × Fin 3} (h : outer3 H2 x y) :
    resOf res2 x.1 ≠ resOf res2 y.1 := by
  rcases h with ⟨h1, h2, hn⟩ | ⟨h1, h2, h3, h4, hn⟩ | ⟨hx, hy, hadj⟩
  · have hne := near_residue_ne hn
    intro he
    have hv := congrArg Fin.val he
    simp only [resOf, show x.1.val < 50 by omega, show y.1.val < 50 by omega, ↓reduceDIte] at hv
    simp only [colOf] at hne
    omega
  · have hne := near_residue_ne hn
    intro he
    have hv := congrArg Fin.val he
    simp only [resOf, h2, h4, ↓reduceDIte] at hv
    simp only [colOf] at hne
    omega
  · intro he
    simp only [resOf, show ¬ x.1.val < 50 by omega, show ¬ y.1.val < 50 by omega, ↓reduceDIte] at he
    exact hprop _ _ hadj he

private theorem inner3_base_ne {m : ℕ} {res2 : Fin m → Fin 5} {x y : Fin (50 + m) × Fin 3}
    (h : inner3 res2 x y) : x.1 ≠ y.1 := by
  intro he
  rcases h.2 with h | h
  · exact (ne_of_lt h.1) he
  · exact (ne_of_lt h.1) he.symm

private def G3Side {m : ℕ} (H2 : SimpleGraph (Fin m)) (res2 : Fin m → Fin 5)
    (hprop : ∀ u v, H2.Adj u v → res2 u ≠ res2 v) : SimpleGraph (Fin (50 + m) × Fin 3) where
  Adj x y := outer3 H2 x y ∨ inner3 res2 x y
  symm := ⟨fun _ _ h => h.elim (Or.inl ∘ outer3_symm) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => outer3_res_ne hprop h rfl) (fun h => inner3_base_ne h rfl)⟩

private theorem outer3_outer3_inner3 {m : ℕ} {H2 : SimpleGraph (Fin m)} {res2 : Fin m → Fin 5}
    (huniq : ∀ u v w, H2.Adj u v → H2.Adj u w → res2 v = res2 w → v = w)
    {x y z : Fin (50 + m) × Fin 3}
    (hxy : outer3 H2 x y) (hxz : outer3 H2 x z) (hyz : inner3 res2 y z) : False := by
  apply inner3_base_ne hyz
  rcases hxy with ⟨hx1, hy1, hny⟩ | ⟨hx1, hx2, hy1, hy2, hny⟩ | ⟨hx, hy, hadjy⟩ <;>
    rcases hxz with ⟨hx1', hz1, hnz⟩ | ⟨hx1', hx2', hz1, hz2, hnz⟩ | ⟨hx', hz, hadjz⟩
  · have hres := congrArg Fin.val hyz.1
    simp only [resOf, show y.1.val < 50 by omega, show z.1.val < 50 by omega, ↓reduceDIte] at hres
    have hcol := near_unique hny hnz (by simp only [colOf]; omega)
    have hcv := congrArg Fin.val hcol
    simp only [colOf] at hcv
    exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · have hres := congrArg Fin.val hyz.1
    simp only [resOf, hy2, hz2, ↓reduceDIte] at hres
    have hcol := near_unique hny hnz (by simp only [colOf]; omega)
    have hcv := congrArg Fin.val hcol
    simp only [colOf] at hcv
    exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · have hres := hyz.1
    simp only [resOf, show ¬ y.1.val < 50 by omega, show ¬ z.1.val < 50 by omega, ↓reduceDIte] at hres
    have heq := huniq _ _ _ hadjy hadjz hres
    have hv : y.1.val - 50 = z.1.val - 50 := congrArg Fin.val heq
    exact Fin.ext (by omega)

private theorem outer3_triangle {m : ℕ} {H2 : SimpleGraph (Fin m)} (htf : H2.CliqueFree 3)
    {x y z : Fin (50 + m) × Fin 3}
    (hxy : outer3 H2 x y) (hxz : outer3 H2 x z) (hyz : outer3 H2 y z) : False := by
  rcases hxy with ⟨hx1, hy1, h1⟩ | ⟨hx1, hx2, hy1, hy2, h1⟩ | ⟨hx, hy, h1⟩ <;>
    rcases hxz with ⟨hx1', hz1, h2⟩ | ⟨hx1', hx2', hz1, hz2, h2⟩ | ⟨hx', hz, h2⟩ <;>
    rcases hyz with ⟨hy1', hz1', h3⟩ | ⟨hy1', hy2', hz1', hz2', h3⟩ | ⟨hy', hz', h3⟩
  · exact near_triangle h1 h2 h3
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact near_triangle h1 h2 h3
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact htf {⟨x.1.val - 50, by omega⟩, ⟨y.1.val - 50, by omega⟩, ⟨z.1.val - 50, by omega⟩}
      (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)

private theorem inner3_triangle {m : ℕ} {res2 : Fin m → Fin 5}
    {x y z : Fin (50 + m) × Fin 3}
    (hxy : inner3 res2 x y) (hxz : inner3 res2 x z) (hyz : inner3 res2 y z) : False := by
  rcases hxy.2 with hxy | hyx <;> rcases hxz.2 with hxz | hzx <;>
    rcases hyz.2 with hyz | hzy <;>
    simp only [forward3, Fin.lt_def, nextColor, Fin.ext_iff] at * <;> omega

private theorem G3Side_tf {m : ℕ} {H2 : SimpleGraph (Fin m)} {res2 : Fin m → Fin 5}
    (htf : H2.CliqueFree 3)
    (hprop : ∀ u v, H2.Adj u v → res2 u ≠ res2 v)
    (huniq : ∀ u v w, H2.Adj u v → H2.Adj u w → res2 v = res2 w → v = w) :
    (G3Side H2 res2 hprop).CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨x, y, z, hxyne, hxzne, hyzne, rfl⟩ := card_eq_three.mp ht.2
  have hxy := ht.1 (by simp) (by simp) hxyne
  have hxz := ht.1 (by simp) (by simp) hxzne
  have hyz := ht.1 (by simp) (by simp) hyzne
  rcases hxy with hxy | hxy <;> rcases hxz with hxz | hxz <;> rcases hyz with hyz | hyz
  · exact outer3_triangle htf hxy hxz hyz
  · exact outer3_outer3_inner3 huniq hxy hxz hyz
  · exact outer3_outer3_inner3 huniq (outer3_symm hxy) hyz hxz
  · exact outer3_res_ne hprop hxy (hxz.1.trans hyz.1.symm)
  · exact outer3_outer3_inner3 huniq (outer3_symm hxz) (outer3_symm hyz) hxy
  · exact outer3_res_ne hprop hxz (hxy.1.trans hyz.1)
  · exact outer3_res_ne hprop hyz (hxy.1.symm.trans hxz.1)
  · exact inner3_triangle hxy hxz hyz

private theorem G3Side_indep_bound {m a2 : ℕ} {H2 : SimpleGraph (Fin m)} {res2 : Fin m → Fin 5}
    (hprop : ∀ u v, H2.Adj u v → res2 u ≠ res2 v)
    (hα : ∀ I : Finset (Fin m), H2.IsIndepSet (I : Set (Fin m)) → I.card ≤ a2)
    (s : Finset (Fin (50 + m) × Fin 3))
    (hs : (G3Side H2 res2 hprop).IsIndepSet (s : Set (Fin (50 + m) × Fin 3))) :
    s.card ≤ 23 + a2 := by
  let bases : Finset (Fin (50 + m)) := s.image Prod.fst
  let fiber : Fin (50 + m) → Finset (Fin 3) := fun a => univ.filter (fun z => (a, z) ∈ s)
  have hmem_fib : ∀ {a : Fin (50 + m)} {z : Fin 3}, z ∈ fiber a ↔ (a, z) ∈ s := fun {a z} => by
    simp [fiber]
  have hfib_pos : ∀ {a : Fin (50 + m)}, a ∈ bases → 0 < (fiber a).card := by
    intro a ha
    obtain ⟨⟨b, z⟩, hz, h⟩ := mem_image.mp ha
    change b = a at h; subst h
    exact card_pos.mpr ⟨z, hmem_fib.mpr hz⟩
  have hpair_lt : ∀ {a b : Fin (50 + m)}, a < b → resOf res2 a = resOf res2 b →
      (fiber a).card + (fiber b).card ≤ 3 := by
    intro a b hlt hres
    have hd : Disjoint ((fiber a).image nextColor) (fiber b) := by
      rw [Finset.disjoint_left]
      intro z hz hb
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      have hne : (a, w) ≠ (b, nextColor w) := fun h => (ne_of_lt hlt) (congrArg Prod.fst h)
      exact hs (hmem_fib.mp hw) (hmem_fib.mp hb) hne (Or.inr ⟨hres, Or.inl ⟨hlt, rfl⟩⟩)
    have h := card_le_univ (((fiber a).image nextColor) ∪ fiber b)
    rw [card_union_of_disjoint hd, card_image_of_injective _ nextColor_inj, Fintype.card_fin] at h
    exact h
  have hpair : ∀ {a b : Fin (50 + m)}, a ≠ b → resOf res2 a = resOf res2 b →
      (fiber a).card + (fiber b).card ≤ 3 := by
    intro a b hne hres
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpair_lt h hres
    · rw [Nat.add_comm]; exact hpair_lt h hres.symm
  let heavy : Finset (Fin (50 + m)) := bases.filter (fun a => 2 ≤ (fiber a).card)
  let full : Finset (Fin (50 + m)) := bases.filter (fun a => 3 ≤ (fiber a).card)
  have hres_inj : Set.InjOn (resOf res2) (heavy : Set (Fin (50 + m))) := by
    intro a ha b hb hres
    by_contra hne
    have hp := hpair hne hres
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  have hheavy : heavy.card ≤ 5 := by
    have h := card_le_univ (heavy.image (resOf res2))
    rw [card_image_of_injOn hres_inj, Fintype.card_fin] at h
    exact h
  have hcard_fib : ∀ a : Fin (50 + m), (s.filter (fun x => x.1 = a)).card = (fiber a).card := by
    intro a
    apply card_bij (fun x _ => x.2)
    · intro x hx
      obtain ⟨hm, he⟩ := mem_filter.mp hx
      exact hmem_fib.mpr (by simpa only [← he] using hm)
    · intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    · intro z hz
      exact ⟨(a, z), mem_filter.mpr ⟨hmem_fib.mp hz, rfl⟩, rfl⟩
  have hcount : s.card = bases.card + heavy.card + full.card := by
    rw [card_eq_sum_card_image Prod.fst s]
    calc _ = ∑ a ∈ bases, ((1 : ℕ) + (if 2 ≤ (fiber a).card then 1 else 0) +
          (if 3 ≤ (fiber a).card then 1 else 0)) := by
          apply sum_congr rfl
          intro a ha
          rw [hcard_fib]
          have hp := hfib_pos ha
          have hle : (fiber a).card ≤ 3 := by simpa using card_le_univ (fiber a)
          split <;> split <;> omega
      _ = _ := by simp [heavy, full, sum_add_distrib]
  have hsplit3 : ∀ T : Finset (Fin (50 + m)),
      T.card = (T.filter (fun a => sideOf a = 0)).card +
        (T.filter (fun a => sideOf a = 1)).card +
        (T.filter (fun a => sideOf a = 2)).card := by
    intro T
    rw [card_eq_sum_card_fiberwise (f := sideOf) (t := (univ : Finset (Fin 3))) (fun _ _ => mem_univ _)]
    rw [Fin.sum_univ_three]
  -- Sides 0 and 1 via auxBound (exact 30-vertex check)
  have hside_aux : ∀ p : Fin 2,
      (bases.filter (fun a => sideOf a = ⟨p.val, by omega⟩)).card +
      (univ.filter (fun c : Fin 5 => ∀ a ∈ bases, sideOf a = ⟨p.val, by omega⟩ → resOf res2 a ≠ c)).card ≤ 9 := by
    intro p
    let sp : Fin 3 := ⟨p.val, by omega⟩
    let proj : Finset (Fin 30) := (bases.filter (fun a => sideOf a = sp)).image (fun a => colTag (colOf a))
    let gaps : Finset (Fin 5) := univ.filter (fun c => ∀ a ∈ bases, sideOf a = sp → resOf res2 a ≠ c)
    let pad : Finset (Fin 30) := proj ∪ gaps.image padTag
    have hind_pad : (pad : Set (Fin 30)).Pairwise (fun x y => auxAdj x y = false) := by
      intro x hx y hy _
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        obtain ⟨hau, hap⟩ := mem_filter.mp ha
        obtain ⟨hbu, hbp⟩ := mem_filter.mp hb
        apply (aux_columns _ _).mpr
        intro hab
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hau
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hbu
        have houter : outer3 H2 u v := by
          fin_cases p
          · exact Or.inl ⟨sideOf_eq_zero hap, sideOf_eq_zero hbp, hab⟩
          · have hu1 := sideOf_eq_one hap
            have hv1 := sideOf_eq_one hbp
            exact Or.inr (Or.inl ⟨hu1.1, hu1.2, hv1.1, hv1.2, hab⟩)
        have hne : u ≠ v := fun e => outer3_res_ne hprop houter (by rw [e])
        exact hs hu hv hne (Or.inl houter)
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
        apply (aux_column_pad _ _).mpr
        intro he
        have ha50 : a.val < 50 := by
          have hap := (mem_filter.mp ha).2
          fin_cases p
          · have := sideOf_eq_zero hap; omega
          · exact (sideOf_eq_one hap).2
        have hres_eq : resOf res2 a = c := by
          simp only [resOf, ha50, ↓reduceDIte]
          apply Fin.ext
          change a.val % 5 = c.val
          change (a.val % 25) % 5 = c.val at he
          omega
        exact (mem_filter.mp hc).2 a (mem_filter.mp ha).1 (mem_filter.mp ha).2 hres_eq
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        apply (aux_pad_column _ _).mpr
        intro he
        have ha50 : a.val < 50 := by
          have hap := (mem_filter.mp ha).2
          fin_cases p
          · have := sideOf_eq_zero hap; omega
          · exact (sideOf_eq_one hap).2
        have hres_eq : resOf res2 a = c := by
          simp only [resOf, ha50, ↓reduceDIte]
          apply Fin.ext
          change a.val % 5 = c.val
          change (a.val % 25) % 5 = c.val at he
          omega
        exact (mem_filter.mp hc).2 a (mem_filter.mp ha).1 (mem_filter.mp ha).2 hres_eq
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        obtain ⟨b, _, rfl⟩ := mem_image.mp hy
        exact aux_pads a b
    have hdisj : Disjoint proj (gaps.image padTag) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      obtain ⟨c, _, he⟩ := mem_image.mp hy
      have hv := congrArg Fin.val he
      have hj := (colOf a).isLt
      simp only [colTag, padTag] at hv
      omega
    have hcard_pad : pad.card = (bases.filter (fun a => sideOf a = sp)).card + gaps.card := by
      dsimp only [pad]
      rw [card_union_of_disjoint hdisj]
      have hpinj : Function.Injective padTag := fun a b h => by
        have hv := congrArg Fin.val h; simp only [padTag] at hv; exact Fin.ext (by omega)
      rw [card_image_of_injective _ hpinj]
      congr 1
      apply card_image_of_injOn
      intro a ha b hb he
      have hap := (mem_filter.mp ha).2
      have hbp := (mem_filter.mp hb).2
      have hcv : a.val % 25 = b.val % 25 := by
        simpa [colTag, colOf] using congrArg (fun j : Fin 30 => j.val) he
      apply Fin.ext
      fin_cases p
      · have := sideOf_eq_zero hap; have := sideOf_eq_zero hbp; omega
      · have := sideOf_eq_one hap; have := sideOf_eq_one hbp; omega
    have hb := auxBound pad hind_pad
    rw [hcard_pad] at hb
    exact hb
  -- Full bases on sides != p inject into gaps of side p
  have hfull_gaps : ∀ p : Fin 2,
      (full.filter (fun a => sideOf a ≠ ⟨p.val, by omega⟩)).card ≤
      (univ.filter (fun c : Fin 5 => ∀ a ∈ bases, sideOf a = ⟨p.val, by omega⟩ → resOf res2 a ≠ c)).card := by
    intro p
    let sp : Fin 3 := ⟨p.val, by omega⟩
    apply card_le_card_of_injOn (resOf res2)
    · intro a ha
      obtain ⟨hfa, hne_side⟩ := mem_filter.mp ha
      have h3 := (mem_filter.mp hfa).2
      refine mem_filter.mpr ⟨mem_univ _, fun b hb hbp hres => ?_⟩
      have hne : a ≠ b := fun e => hne_side (e ▸ hbp)
      have hp := hpair hne hres.symm
      have hbp' := hfib_pos hb
      omega
    · intro a ha b hb he
      apply hres_inj
      · have hfa := mem_filter.mp (mem_filter.mp ha).1
        exact mem_filter.mpr ⟨hfa.1, by have := hfa.2; omega⟩
      · have hfb := mem_filter.mp (mem_filter.mp hb).1
        exact mem_filter.mpr ⟨hfb.1, by have := hfb.2; omega⟩
      · exact he
  -- Side 2 bases form an independent set in H2 => card <= a2
  have hside2 : (bases.filter (fun a => sideOf a = 2)).card ≤ a2 := by
    let B2 := bases.filter (fun a => sideOf a = 2)
    have hge50 : ∀ a ∈ B2, 50 ≤ a.val := fun a ha => sideOf_eq_two (mem_filter.mp ha).2
    by_cases hm0 : m = 0
    · have hB0 : B2 = ∅ := eq_empty_of_forall_notMem fun a ha => by
        have := hge50 a ha; have := a.isLt; omega
      change B2.card ≤ a2; rw [hB0]; simp
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      let f : Fin (50 + m) → Fin m := fun a => if h : 50 ≤ a.val then ⟨a.val - 50, by omega⟩ else ⟨0, hmpos⟩
      have hfinj : Set.InjOn f (B2 : Set (Fin (50 + m))) := by
        intro a ha b hb he
        have ha50 := hge50 a ha
        have hb50 := hge50 b hb
        simp only [f, ha50, hb50, ↓reduceDIte] at he
        have hv : a.val - 50 = b.val - 50 := congrArg Fin.val he
        exact Fin.ext (by omega)
      have hind2 : H2.IsIndepSet ((B2.image f : Finset (Fin m)) : Set (Fin m)) := by
        intro x hx y hy hxy hadj
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        have ha50 := hge50 a ha
        have hb50 := hge50 b hb
        simp only [f, ha50, hb50, ↓reduceDIte] at hadj
        obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
        have hne : u ≠ v := fun e => hxy (by rw [e])
        exact hs hu hv hne (Or.inl (Or.inr (Or.inr ⟨ha50, hb50, hadj⟩)))
      have hle := hα (B2.image f) hind2
      rwa [card_image_of_injOn hfinj] at hle
  -- Combine side 0, side 1, side 2!
  have h0 := hside_aux 0
  have h1 := hside_aux 1
  have hg0 := hfull_gaps 0
  have hg1 := hfull_gaps 1
  have hf_ne0 : (full.filter (fun a => sideOf a ≠ 0)).card =
      (full.filter (fun a => sideOf a = 1)).card + (full.filter (fun a => sideOf a = 2)).card := by
    have hdisj : Disjoint (full.filter (fun a => sideOf a = 1)) (full.filter (fun a => sideOf a = 2)) := by
      rw [Finset.disjoint_left]; intro a h1' h2'
      have := (mem_filter.mp h1').2; have := (mem_filter.mp h2').2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext a; simp only [mem_filter, mem_union]
    have hlt := (sideOf a).isLt
    constructor
    · rintro ⟨h1', h2'⟩
      have : sideOf a = 1 ∨ sideOf a = 2 := by
        have hv : (sideOf a).val ≠ 0 := fun e => h2' (Fin.ext e)
        rcases (by omega : (sideOf a).val = 1 ∨ (sideOf a).val = 2) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases this with h | h
      · exact Or.inl ⟨h1', h⟩
      · exact Or.inr ⟨h1', h⟩
    · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;> refine ⟨h1', ?_⟩ <;> rw [h2'] <;> decide
  have hf_ne1 : (full.filter (fun a => sideOf a ≠ 1)).card =
      (full.filter (fun a => sideOf a = 0)).card + (full.filter (fun a => sideOf a = 2)).card := by
    have hdisj : Disjoint (full.filter (fun a => sideOf a = 0)) (full.filter (fun a => sideOf a = 2)) := by
      rw [Finset.disjoint_left]; intro a h0' h2'
      have := (mem_filter.mp h0').2; have := (mem_filter.mp h2').2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1; ext a; simp only [mem_filter, mem_union]
    have hlt := (sideOf a).isLt
    constructor
    · rintro ⟨h1', h2'⟩
      have : sideOf a = 0 ∨ sideOf a = 2 := by
        have hv : (sideOf a).val ≠ 1 := fun e => h2' (Fin.ext e)
        rcases (by omega : (sideOf a).val = 0 ∨ (sideOf a).val = 2) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases this with h | h
      · exact Or.inl ⟨h1', h⟩
      · exact Or.inr ⟨h1', h⟩
    · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;> refine ⟨h1', ?_⟩ <;> rw [h2'] <;> decide
  have hspB := hsplit3 bases
  have hspF := hsplit3 full
  change (bases.filter (fun a => sideOf a = 0)).card + _ ≤ 9 at h0
  change (bases.filter (fun a => sideOf a = 1)).card + _ ≤ 9 at h1
  change (full.filter (fun a => sideOf a ≠ 0)).card ≤ _ at hg0
  change (full.filter (fun a => sideOf a ≠ 1)).card ≤ _ at hg1
  omega

private theorem H_le_of_witness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (α : ℕ)
    (hα : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ α)
    {n : ℕ} (hn : n ≤ Fintype.card V) : Erdos151.H n ≤ α := by
  let e1 : Fin n ↪ Fin (Fintype.card V) := Fin.castLEEmb hn
  let e2 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let emb : Fin n ↪ V := e1.trans e2.toEmbedding
  let F : SimpleGraph (Fin n) := G.comap emb
  have hF : F.CliqueFree 3 := by
    intro s hs
    apply hG (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun G' _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hI⟩ := hk F hF
    have hi : G.IsIndepSet ((s.map emb : Finset V) : Set V) := by
      intro x hx y hy hne hab
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hI.isIndepSet hu hv (fun h => hne (congrArg emb h)) hab
    simpa [hI.card_eq] using hα (s.map emb) hi

private theorem H_le_of_side2 {m a2 n : ℕ}
    (H2 : SimpleGraph (Fin m)) (res2 : Fin m → Fin 5)
    (htf : H2.CliqueFree 3)
    (hprop : ∀ u v, H2.Adj u v → res2 u ≠ res2 v)
    (huniq : ∀ u v w, H2.Adj u v → H2.Adj u w → res2 v = res2 w → v = w)
    (hα : ∀ I : Finset (Fin m), H2.IsIndepSet (I : Set (Fin m)) → I.card ≤ a2)
    (hn : n ≤ (50 + m) * 3) : Erdos151.H n ≤ 23 + a2 :=
  H_le_of_witness (G3Side H2 res2 hprop) (G3Side_tf htf hprop huniq) (23 + a2)
    (G3Side_indep_bound hprop hα) (by simpa using hn)

-- Instantiation 1: H2 = K2 => R(3, 25) >= 157
private theorem R325_ge_157 {n : ℕ} (hH : Erdos151.H n = 25) : 157 ≤ n := by
  let H2 : SimpleGraph (Fin 2) := ⊤
  let res2 : Fin 2 → Fin 5 := fun a => ⟨a.val, by omega⟩
  have htf : H2.CliqueFree 3 := fun t ht => by
    have := card_le_univ t; rw [ht.2] at this; simp at this
  have hprop : ∀ u v, H2.Adj u v → res2 u ≠ res2 v := fun u v h he =>
    h (Fin.ext (by simpa [res2] using congrArg Fin.val he))
  have huniq : ∀ u v w, H2.Adj u v → H2.Adj u w → res2 v = res2 w → v = w := fun _ v w _ _ he =>
    Fin.ext (by simpa [res2] using congrArg Fin.val he)
  have hα : ∀ I : Finset (Fin 2), H2.IsIndepSet (I : Set (Fin 2)) → I.card ≤ 1 := fun I hI => by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
    exact hI ha hb hab hab
  by_contra hlt
  have hle := H_le_of_side2 H2 res2 htf hprop huniq hα (n := n) (by omega)
  omega

-- Reusable C5 helper
private def c5adj (a b : Fin 5) : Bool := (a - b == 1) || (a - b == 4)

private lemma c5_symm : ∀ a b : Fin 5, c5adj a b = true → c5adj b a = true := by decide
private lemma c5_irrefl : ∀ a : Fin 5, c5adj a a = false := by decide
private lemma c5_tf : ∀ a b c : Fin 5, ¬ (c5adj a b = true ∧ c5adj a c = true ∧ c5adj b c = true) := by decide
private lemma c5_ind : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
    c5adj a b = true ∨ c5adj a c = true ∨ c5adj b c = true := by decide

-- Instantiation 2: H2 = C5 => R(3, 26) >= 166
private theorem R326_ge_166 {n : ℕ} (hH : Erdos151.H n = 26) : 166 ≤ n := by
  let H2 : SimpleGraph (Fin 5) := {
    Adj := fun a b => c5adj a b = true
    symm := ⟨fun a b h => c5_symm a b h⟩
    loopless := ⟨fun a h => by rw [c5_irrefl a] at h; cases h⟩
  }
  have htf : H2.CliqueFree 3 := fun t ht => by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
    exact c5_tf a b c ⟨ht.1 (by simp) (by simp) hab, ht.1 (by simp) (by simp) hac, ht.1 (by simp) (by simp) hbc⟩
  have hprop : ∀ u v, H2.Adj u v → u ≠ v := fun u v h => h.ne
  have huniq : ∀ u v w, H2.Adj u v → H2.Adj u w → v = w → v = w := fun _ _ _ _ _ h => h
  have hα : ∀ I : Finset (Fin 5), H2.IsIndepSet (I : Set (Fin 5)) → I.card ≤ 2 := fun I hI => by
    by_contra! hgt
    obtain ⟨T, hTI, hTc⟩ := exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
    rcases c5_ind a b c hab hac hbc with h | h | h
    · exact hI (hTI (by simp)) (hTI (by simp)) hab h
    · exact hI (hTI (by simp)) (hTI (by simp)) hac h
    · exact hI (hTI (by simp)) (hTI (by simp)) hbc h
  by_contra hlt
  have hle := H_le_of_side2 H2 id htf hprop huniq hα (n := n) (by omega)
  omega

-- Instantiation 3: H2 = C5 ⊔ K2 => R(3, 27) >= 172
private def adj7 (a b : Fin 7) : Bool :=
  if ha : a.val < 5 then
    if hb : b.val < 5 then c5adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ else false
  else
    if b.val < 5 then false else a != b

private def res7 (a : Fin 7) : Fin 5 := ⟨a.val % 5, by omega⟩

private lemma h7_symm : ∀ a b : Fin 7, adj7 a b = true → adj7 b a = true := by decide
private lemma h7_irrefl : ∀ a : Fin 7, adj7 a a = false := by decide
private lemma h7_tf : ∀ a b c : Fin 7, ¬ (adj7 a b = true ∧ adj7 a c = true ∧ adj7 b c = true) := by decide
private lemma h7_prop : ∀ a b : Fin 7, adj7 a b = true → res7 a ≠ res7 b := by decide
private lemma h7_uniq : ∀ a b c : Fin 7, adj7 a b = true → adj7 a c = true → res7 b = res7 c → b = c := by decide

private theorem R327_ge_172 {n : ℕ} (hH : Erdos151.H n = 27) : 172 ≤ n := by
  let H2 : SimpleGraph (Fin 7) := {
    Adj := fun a b => adj7 a b = true
    symm := ⟨fun a b h => h7_symm a b h⟩
    loopless := ⟨fun a h => by rw [h7_irrefl a] at h; cases h⟩
  }
  have htf : H2.CliqueFree 3 := fun t ht => by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
    exact h7_tf a b c ⟨ht.1 (by simp) (by simp) hab, ht.1 (by simp) (by simp) hac, ht.1 (by simp) (by simp) hbc⟩
  have hα : ∀ I : Finset (Fin 7), H2.IsIndepSet (I : Set (Fin 7)) → I.card ≤ 3 := fun I hI => by
    let I1 := I.filter (fun a : Fin 7 => a.val < 5)
    let I2 := I.filter (fun a : Fin 7 => ¬ a.val < 5)
    have hcard : I.card = I1.card + I2.card := (card_filter_add_card_filter_not _).symm
    have h1 : I1.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨T, hTI, hTc⟩ := exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
      have ha : a.val < 5 := (mem_filter.mp (hTI (by simp))).2
      have hb : b.val < 5 := (mem_filter.mp (hTI (by simp))).2
      have hc : c.val < 5 := (mem_filter.mp (hTI (by simp))).2
      have hab' : (⟨a.val, ha⟩ : Fin 5) ≠ ⟨b.val, hb⟩ := fun e =>
        hab (Fin.ext (show a.val = b.val from congrArg (fun x : Fin 5 => x.val) e))
      have hac' : (⟨a.val, ha⟩ : Fin 5) ≠ ⟨c.val, hc⟩ := fun e =>
        hac (Fin.ext (show a.val = c.val from congrArg (fun x : Fin 5 => x.val) e))
      have hbc' : (⟨b.val, hb⟩ : Fin 5) ≠ ⟨c.val, hc⟩ := fun e =>
        hbc (Fin.ext (show b.val = c.val from congrArg (fun x : Fin 5 => x.val) e))
      rcases c5_ind ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ hab' hac' hbc' with h | h | h
      · exact hI (mem_filter.mp (hTI (by simp))).1 (mem_filter.mp (hTI (by simp))).1 hab (by simp [H2, adj7, ha, hb, h])
      · exact hI (mem_filter.mp (hTI (by simp))).1 (mem_filter.mp (hTI (by simp))).1 hac (by simp [H2, adj7, ha, hc, h])
      · exact hI (mem_filter.mp (hTI (by simp))).1 (mem_filter.mp (hTI (by simp))).1 hbc (by simp [H2, adj7, hb, hc, h])
    have h2 : I2.card ≤ 1 := by
      by_contra! hgt
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
      have ha5 : ¬ a.val < 5 := (mem_filter.mp ha).2
      have hb5 : ¬ b.val < 5 := (mem_filter.mp hb).2
      exact hI (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab (by simp [H2, adj7, ha5, hb5, hab])
    omega
  by_contra hlt
  have hle := H_le_of_side2 H2 res7 htf h7_prop h7_uniq hα (n := n) (by omega)
  omega

-- Instantiation 4: H2 = C5 ⊔ C5 => R(3, 28) >= 181
private def adj10 (a b : Fin 10) : Bool :=
  (a.val / 5 == b.val / 5) && c5adj ⟨a.val % 5, by omega⟩ ⟨b.val % 5, by omega⟩

private def res10 (a : Fin 10) : Fin 5 := ⟨a.val % 5, by omega⟩

private lemma h10_symm : ∀ a b : Fin 10, adj10 a b = true → adj10 b a = true := by decide
private lemma h10_irrefl : ∀ a : Fin 10, adj10 a a = false := by decide
private lemma h10_tf : ∀ a b c : Fin 10, ¬ (adj10 a b = true ∧ adj10 a c = true ∧ adj10 b c = true) := by decide
private lemma h10_prop : ∀ a b : Fin 10, adj10 a b = true → res10 a ≠ res10 b := by decide
private lemma h10_uniq : ∀ a b c : Fin 10, adj10 a b = true → adj10 a c = true → res10 b = res10 c → b = c := by decide

private theorem R328_ge_181 {n : ℕ} (hH : Erdos151.H n = 28) : 181 ≤ n := by
  let H2 : SimpleGraph (Fin 10) := {
    Adj := fun a b => adj10 a b = true
    symm := ⟨fun a b h => h10_symm a b h⟩
    loopless := ⟨fun a h => by rw [h10_irrefl a] at h; cases h⟩
  }
  have htf : H2.CliqueFree 3 := fun t ht => by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
    exact h10_tf a b c ⟨ht.1 (by simp) (by simp) hab, ht.1 (by simp) (by simp) hac, ht.1 (by simp) (by simp) hbc⟩
  have hα : ∀ I : Finset (Fin 10), H2.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4 := fun I hI => by
    let I1 := I.filter (fun a : Fin 10 => a.val / 5 = 0)
    let I2 := I.filter (fun a : Fin 10 => ¬ a.val / 5 = 0)
    have hcard : I.card = I1.card + I2.card := (card_filter_add_card_filter_not _).symm
    have hpart : ∀ q : ℕ, (I.filter (fun a : Fin 10 => a.val / 5 = q)).card ≤ 2 := by
      intro q
      by_contra! hgt
      obtain ⟨T, hTI, hTc⟩ := exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
      have ha : a.val / 5 = q := (mem_filter.mp (hTI (by simp))).2
      have hb : b.val / 5 = q := (mem_filter.mp (hTI (by simp))).2
      have hc : c.val / 5 = q := (mem_filter.mp (hTI (by simp))).2
      have hab' : (⟨a.val % 5, by omega⟩ : Fin 5) ≠ ⟨b.val % 5, by omega⟩ := fun e => by
        have hv : a.val % 5 = b.val % 5 := congrArg Fin.val e
        exact hab (Fin.ext (by omega))
      have hac' : (⟨a.val % 5, by omega⟩ : Fin 5) ≠ ⟨c.val % 5, by omega⟩ := fun e => by
        have hv : a.val % 5 = c.val % 5 := congrArg Fin.val e
        exact hac (Fin.ext (by omega))
      have hbc' : (⟨b.val % 5, by omega⟩ : Fin 5) ≠ ⟨c.val % 5, by omega⟩ := fun e => by
        have hv : b.val % 5 = c.val % 5 := congrArg Fin.val e
        exact hbc (Fin.ext (by omega))
      rcases c5_ind ⟨a.val % 5, by omega⟩ ⟨b.val % 5, by omega⟩ ⟨c.val % 5, by omega⟩ hab' hac' hbc' with h | h | h
      · exact hI (mem_filter.mp (hTI (by simp))).1 (mem_filter.mp (hTI (by simp))).1 hab
          (by simp [H2, adj10, ha, hb, h])
      · exact hI (mem_filter.mp (hTI (by simp))).1 (mem_filter.mp (hTI (by simp))).1 hac
          (by simp [H2, adj10, ha, hc, h])
      · exact hI (mem_filter.mp (hTI (by simp))).1 (mem_filter.mp (hTI (by simp))).1 hbc
          (by simp [H2, adj10, hb, hc, h])
    have h1 : I1.card ≤ 2 := hpart 0
    have h2eq : I2 = I.filter (fun a : Fin 10 => a.val / 5 = 1) := by
      ext a; simp only [I2, mem_filter]; constructor <;> rintro ⟨h1', h2'⟩ <;> exact ⟨h1', by omega⟩
    have h2 : I2.card ≤ 2 := h2eq ▸ hpart 1
    omega
  by_contra hlt
  have hle := H_le_of_side2 H2 res10 htf h10_prop h10_uniq hα (n := n) (by omega)
  omega

-- C_5 blowup proves `2 * Erdos151.H n ≤ n` for ALL `10 ≤ Erdos151.H n`!
private theorem two_mul_H_le {n : ℕ} (hH : 10 ≤ Erdos151.H n) : 2 * Erdos151.H n ≤ n := by
  let t := (Erdos151.H n - 1) / 2
  let C5t : SimpleGraph (Fin 5 × Fin t) := {
    Adj := fun u v => c5adj u.1 v.1 = true
    symm := ⟨fun u v h => c5_symm u.1 v.1 h⟩
    loopless := ⟨fun u h => by rw [c5_irrefl u.1] at h; cases h⟩
  }
  have htf : C5t.CliqueFree 3 := fun s hs => by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hs.2
    exact c5_tf a.1 b.1 c.1 ⟨hs.1 (by simp) (by simp) hab, hs.1 (by simp) (by simp) hac, hs.1 (by simp) (by simp) hbc⟩
  have hα : ∀ I : Finset (Fin 5 × Fin t), C5t.IsIndepSet (I : Set (Fin 5 × Fin t)) → I.card ≤ 2 * t := by
    intro I hI
    let P := I.image Prod.fst
    have hP : P.card ≤ 2 := by
      by_contra! hgt
      obtain ⟨T, hTP, hTc⟩ := exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
      obtain ⟨u, hu, hua⟩ := mem_image.mp (hTP (show a ∈ ({a, b, c} : Finset (Fin 5)) by simp))
      obtain ⟨v, hv, hvb⟩ := mem_image.mp (hTP (show b ∈ ({a, b, c} : Finset (Fin 5)) by simp))
      obtain ⟨w, hw, hwc⟩ := mem_image.mp (hTP (show c ∈ ({a, b, c} : Finset (Fin 5)) by simp))
      rw [← hua, ← hvb] at hab
      rw [← hua, ← hwc] at hac
      rw [← hvb, ← hwc] at hbc
      rcases c5_ind u.1 v.1 w.1 hab hac hbc with h | h | h
      · exact hI hu hv (fun e => hab (congrArg Prod.fst e)) h
      · exact hI hu hw (fun e => hac (congrArg Prod.fst e)) h
      · exact hI hv hw (fun e => hbc (congrArg Prod.fst e)) h
    have hfib : ∀ r : Fin 5, (I.filter (fun p => p.1 = r)).card ≤ t := fun r => by
      have hinj : Set.InjOn Prod.snd (I.filter (fun p => p.1 = r) : Set (Fin 5 × Fin t)) := by
        intro p hp q hq he
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      calc (I.filter (fun p => p.1 = r)).card
          = ((I.filter (fun p => p.1 = r)).image Prod.snd).card := (card_image_of_injOn hinj).symm
        _ ≤ (univ : Finset (Fin t)).card := card_le_univ _
        _ = t := by simp
    rw [card_eq_sum_card_image Prod.fst I]
    calc ∑ r ∈ P, (I.filter (fun p => p.1 = r)).card
        ≤ ∑ _r ∈ P, t := sum_le_sum fun r _ => hfib r
      _ = P.card * t := by simp
      _ ≤ 2 * t := Nat.mul_le_mul_right t hP
  by_contra hlt
  have hle5t : n ≤ 5 * t := by omega
  have hle := H_le_of_witness C5t htf (2 * t) hα (n := n) (by simpa using hle5t)
  omega

end Ramsey3Side

/- ============================================================================
   Part 2: Universal Degree-Variance & Global Triangle Bound `LocalDegreeVariance`
   (Extending `@Brian-Otten` PR #378027 and `@liwenbo92` PR #396664)
   ============================================================================ -/
namespace LocalDegreeVariance

open Finset SimpleGraph
open scoped Classical BigOperators

private def Free {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private def Fits {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

private def Assign {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

private def FirstCharge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  G.Adj x y ∧ Assign G S x y ∧
    ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, G.Adj x a → G.Adj x b →
      ¬ G.Adj y a → ¬ G.Adj y b → a = b

private def SecondCharge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  FirstCharge G S x y ∧ ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z

private lemma transpose_count {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma transpose_edges {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  refine (transpose_count A B G.Adj).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

private lemma free_insert {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {x : Fin n}
    (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

private lemma free_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

private lemma free_union {n : ℕ} {G : SimpleGraph (Fin n)} {K A : Finset (Fin n)}
    (hk : Free G K) (ha : Free G A)
    (hka : ∀ x ∈ K, Fits G A x) (hak : ∀ x ∈ A, Fits G K x) :
    Free G (K ∪ A) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha0 with ha0 | ha0 <;>
    rcases mem_union.mp hb0 with hb0 | hb0 <;>
    rcases mem_union.mp hc0 with hc0 | hc0
  · exact hk a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  · exact hak c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact hak b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka a ha0 b hb0 c hc0 hab hac hbc
  · exact hak a ha0 b hb0 c hc0 hab hac hbc
  · exact hka b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact ha a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩

private lemma hit {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

private lemma blocking_edge {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    (h : Free G S) (hm : ∀ u ∉ S, ¬ Free G (insert u S)) (hx : x ∉ S) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  apply hm x hx
  exact free_insert h fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩

private lemma second_of_center {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x y : Fin n}
    (h4 : G.CliqueFree 4) (hxy : G.Adj x y)
    (hall : ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z) : SecondCharge G S x y := by
  refine ⟨⟨hxy, ?_, ?_⟩, hall⟩
  · intro a ha b hb hxa hxb hab
    exact free_neighbors h4 y x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
      a (mem_filter.mpr ⟨mem_univ _, hall a ha hxa⟩)
      b (mem_filter.mpr ⟨mem_univ _, hall b hb hxb⟩) ⟨hxa, hxb, hab⟩
  · intro a ha _ _ hxa _ hya _
    exact (hya (hall a ha hxa)).elim

private lemma first_of_pair {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x y p q : Fin n}
    (hxy : G.Adj x y) (hyp : G.Adj y p) (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ S, G.Adj x z → z = y ∨ z = p ∨ z = q) :
    FirstCharge G S x y := by
  have pair : ∀ z ∈ S.erase y, G.Adj x z → z = p ∨ z = q := fun z hz hxz =>
    (hc z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1
  refine ⟨hxy, ?_, ?_⟩
  · intro a ha b hb hxa hxb hab
    rcases pair a ha hxa with rfl | rfl <;> rcases pair b hb hxb with rfl | rfl
    · exact hab.ne rfl
    · exact hpq hab
    · exact hpq hab.symm
    · exact hab.ne rfl
  · intro a ha b hb hxa hxb hya hyb
    have haq := (pair a ha hxa).resolve_left (fun e => hya (e.symm ▸ hyp))
    have hbq := (pair b hb hxb).resolve_left (fun e => hyb (e.symm ▸ hyp))
    exact haq.trans hbq.symm

private lemma row_bound {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    (h4 : G.CliqueFree 4) (h : Free G S)
    (hm : ∀ u ∉ S, ¬ Free G (insert u S)) (hx : x ∉ S) :
    8 ≤ 2 * (S.filter (G.Adj x)).card + (S.filter (FirstCharge G S x)).card +
      (S.filter (SecondCharge G S x)).card := by
  let N := S.filter (G.Adj x)
  let A := S.filter (FirstCharge G S x)
  let B := S.filter (SecondCharge G S x)
  change 8 ≤ 2 * N.card + A.card + B.card
  by_cases hlarge : 4 ≤ N.card
  · omega
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge h hm hx
  have han : a ∈ N := mem_filter.mpr ⟨ha, hxa⟩
  have hbn : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
  have htwo : 1 < N.card := one_lt_card.mpr ⟨a, han, b, hbn, hab.ne⟩
  have two_units {u : Fin n} (hu : u ∈ S) (hg : SecondCharge G S x u) :
      2 ≤ A.card + B.card := by
    have h1 : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg.1⟩⟩
    have h2 : 0 < B.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg⟩⟩
    omega
  by_cases hsmall : N.card ≤ 2
  · have he : N = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact han
        · exact (mem_singleton.mp hz).symm ▸ hbn
      · rwa [card_pair hab.ne]
    have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b := fun z hz hxz => by
      have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
      simpa only [he, mem_insert, mem_singleton] using hzn
    have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1).symm ▸ hab
    have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_right (mem_erase.mp hz).1).symm ▸ hab.symm
    have h1 : 1 < A.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca.1⟩, b, mem_filter.mpr ⟨hb, hcb.1⟩, hab.ne⟩
    have h2 : 1 < B.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
    omega
  have hlt : ({a, b} : Finset (Fin n)).card < N.card := by rw [card_pair hab.ne]; omega
  obtain ⟨c, hcn, hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hac' : a ≠ c := fun e => hne (e ▸ mem_insert_self a {b})
  have hbc' : b ≠ c := fun e => hne (e ▸ mem_insert_of_mem (mem_singleton_self b))
  have he : N = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_triple_eq_three_iff.mpr ⟨hab.ne, hac', hbc'⟩]; omega
  have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b ∨ z = c := fun z hz hxz => by
    have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hzn
  by_cases hac : G.Adj a c
  · have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz => by
      rcases (hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab
      · exact hac
    have := two_units ha hca; omega
  by_cases hbc : G.Adj b c
  · have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz => by
      have hzb := or_left_comm.mp (hs z (mem_of_mem_erase hz) hxz)
      rcases hzb.resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab.symm
      · exact hbc
    have := two_units hb hcb; omega
  have hca : FirstCharge G S x a := first_of_pair hxa hab hbc hs
  have hcb : FirstCharge G S x b :=
    first_of_pair hxb hab.symm hac (fun z hz hxz => or_left_comm.mp (hs z hz hxz))
  have h1 : 1 < A.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
  omega

private lemma column_bound_gen {n h : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {y : Fin n}
    (hh : 1 ≤ h) (h4 : G.CliqueFree 4)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (hs : Free G S) (hy : y ∈ S) :
    ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card ≤ 2 * h := by
  let A := (univ \ S).filter (fun x => FirstCharge G S x y)
  let B := (univ \ S).filter (fun x => SecondCharge G S x y)
  let R := (S.erase y).filter (fun z => ¬ G.Adj y z ∧ 2 ≤ (A.filter (G.Adj z)).card)
  let K := S.erase y \ R
  change A.card + B.card + 2 * S.card ≤ 2 * h
  have hfirst {x : Fin n} (hx : x ∈ A) : FirstCharge G S x y := (mem_filter.mp hx).2
  have hsecond {x : Fin n} (hx : x ∈ B) : SecondCharge G S x y := (mem_filter.mp hx).2
  have hBA : B ⊆ A := fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (hsecond hx).1⟩
  have hR : R ⊆ S.erase y := filter_subset _ _
  have hK : K ⊆ S.erase y := sdiff_subset
  have hnon {z : Fin n} (hz : z ∈ R) : ¬ G.Adj y z := (mem_filter.mp hz).2.1
  have hN : A ⊆ univ.filter (G.Adj y) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (hfirst hx).1.symm⟩
  have hka : ∀ z ∈ K, Fits G A z := by
    intro z hz a ha b hb hza hzb hab
    by_cases hyz : G.Adj y z
    · exact free_neighbors h4 y z (mem_filter.mpr ⟨mem_univ _, hyz⟩)
        a (hN ha) b (hN hb) ⟨hza, hzb, hab⟩
    have htwo : 1 < (A.filter (G.Adj z)).card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hza⟩, b, mem_filter.mpr ⟨hb, hzb⟩, hab.ne⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hK hz, hyz, htwo⟩)
  have hak : ∀ x ∈ A, Fits G K x :=
    fun _ hx a ha b hb => (hfirst hx).2.1 a (hK ha) b (hK hb)
  have hk : Free G K := fun a ha b hb c hc =>
    hs a (mem_of_mem_erase (hK ha)) b (mem_of_mem_erase (hK hb)) c (mem_of_mem_erase (hK hc))
  have ha : Free G A := fun a ha b hb c hc =>
    free_neighbors h4 y a (hN ha) b (hN hb) c (hN hc)
  have hdis : Disjoint K A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp (mem_filter.mp hxA).1).2 (mem_of_mem_erase (hK hx))
  have hsize := hcap _ (free_union hk ha hka hak)
  rw [card_union_of_disjoint hdis] at hsize
  have htwo : ∀ z ∈ R, 2 ≤ ((A \ B).filter (G.Adj z)).card := fun z hz => by
    have hsub : A.filter (G.Adj z) ⊆ (A \ B).filter (G.Adj z) := fun x hx => by
      obtain ⟨hxA, hzx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := fun hxb => hnon hz ((hsecond hxb).2 z (hR hz) hzx.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩, hzx⟩
    exact (mem_filter.mp hz).2.2.trans (card_le_card hsub)
  have hone : ∀ x ∈ A \ B, (R.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    card_le_one.mpr fun a ha b hb =>
      (hfirst (mem_sdiff.mp hx).1).2.2 a (hR (mem_filter.mp ha).1) b (hR (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hnon (mem_filter.mp ha).1) (hnon (mem_filter.mp hb).1)
  have hcharge : 2 * R.card ≤ (A \ B).card := by
    calc 2 * R.card = ∑ _ ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ R, ((A \ B).filter (G.Adj z)).card := sum_le_sum htwo
      _ = ∑ x ∈ A \ B, (R.filter (G.Adj x)).card := transpose_edges G R (A \ B)
      _ ≤ ∑ _ ∈ A \ B, 1 := sum_le_sum hone
      _ = (A \ B).card := (card_eq_sum_ones _).symm
  have hpartition : K.card + R.card = (S.erase y).card := card_sdiff_add_card_eq_card hR
  have hcharges := card_sdiff_add_card_eq_card hBA
  have herase := card_erase_add_one hy
  omega

-- NEW: Keep `∑ y ∈ N(v), deg(y)` instead of bounding `deg(y) ≤ h - 1`!
private lemma weighted_bound_degsum {n h : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1)
    (hcovered : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (h4n : 4 * n ≤ h * h + h + 2) (v : Fin n) :
    4 * n + h * (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      h * h + 3 * h + ∑ y ∈ univ.filter (G.Adj v), (univ.filter (G.Adj y)).card := by
  let N := univ.filter (G.Adj v)
  by_cases hT0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · have hNempty : N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨z, hzv, hzy⟩ := hcovered v y (mem_filter.mp hy).2
      have hpos : 0 < (N.filter (G.Adj y)).card :=
        card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzv.symm⟩, hzy.symm⟩⟩
      have hle : (N.filter (G.Adj y)).card ≤ ∑ u ∈ N, (N.filter (G.Adj u)).card :=
        single_le_sum (f := fun u => (N.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hy
      omega
    change 4 * n + h * N.card + (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤
      h * h + 3 * h + ∑ y ∈ N, (univ.filter (G.Adj y)).card
    rw [hT0, hNempty]
    simp only [card_empty, mul_zero, add_zero, sum_empty]
    omega
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := fun hvS => by
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy =>
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hzN, hyz⟩ := mem_filter.mp hz
          exact hs v hvS y (hvs hy) z (hvs hzN) ⟨(mem_filter.mp hy).2, (mem_filter.mp hzN).2, hyz⟩)
      exact hT0 (sum_eq_zero hzero)
    -- Exact degree sum over S!
    have hdg_exact : (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ y ∈ S, (S.filter (G.Adj y)).card) = ∑ y ∈ S, (univ.filter (G.Adj y)).card := by
      rw [transpose_edges, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      have heq : (univ \ S).filter (G.Adj y) = (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
        ext z; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto
      rw [heq, card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))]
    have hdeg_split : ∑ y ∈ S, (univ.filter (G.Adj y)).card ≤
        (∑ y ∈ N, (univ.filter (G.Adj y)).card) + (S.card - N.card) * (h - 1) := by
      rw [← sum_sdiff hvs, add_comm]
      apply Nat.add_le_add_left
      calc ∑ y ∈ S \ N, (univ.filter (G.Adj y)).card
          ≤ ∑ _y ∈ S \ N, (h - 1) := sum_le_sum fun y _ => by have := hd y; omega
        _ = (S \ N).card * (h - 1) := by simp
        _ = (S.card - N.card) * (h - 1) := by rw [card_sdiff_of_subset hvs]
    have hcol : (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) ≤ S.card * (2 * h) := by
      rw [transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
      have hc := sum_le_sum (s := S) (fun y hy => column_bound_gen (by omega) h4 hcap hs hy)
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hc
      exact hc
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hlink : (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
      calc _ ≤ ∑ y ∈ N, (S.filter (G.Adj y)).card :=
            sum_le_sum fun y _ => card_le_card (filter_subset_filter (G.Adj y) hvs)
        _ ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card :=
            sum_le_sum_of_subset_of_nonneg hvs (fun _ _ _ => Nat.zero_le _)
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    have hNleS : N.card ≤ S.card := card_le_card hvs
    have hScap := hcap S hs
    have hquad : (4 * h + 6) * S.card + 8 ≤ S.card * (2 * S.card) + (2 * h * h + 6 * h) := by
      have h1 : S.card ≤ h - 1 := hScap
      zify [hh, show 1 ≤ h by omega] at h1 ⊢
      nlinarith
    zify [hh, hNleS, show 1 ≤ h by omega] at hdg_exact hdeg_split hcol hrow hlink hsize hquad ⊢
    nlinarith

private lemma six_triangles_le_sum_link {n : ℕ} (G : SimpleGraph (Fin n)) :
    6 * (G.cliqueFinset 3).card ≤
      ∑ v : Fin n, ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
  have hsum3 : 3 * (G.cliqueFinset 3).card =
      ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
    calc 3 * (G.cliqueFinset 3).card
        = ∑ K ∈ G.cliqueFinset 3, (univ.filter (fun v => v ∈ K)).card := by
          have pt (K : Finset (Fin n)) (hK : K ∈ G.cliqueFinset 3) :
              (univ.filter (fun v => v ∈ K)).card = 3 := by
            have he : univ.filter (fun v => v ∈ K) = K := by ext; simp
            rw [he]; exact (mem_cliqueFinset_iff.mp hK).card_eq
          rw [sum_congr rfl pt]; simp [Nat.mul_comm]
      _ = ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
  have hv_le : ∀ v : Fin n, 2 * ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card ≤
      ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
    intro v
    let T := (G.cliqueFinset 3).filter (fun K => v ∈ K)
    let N := univ.filter (G.Adj v)
    have link (K : Finset (Fin n)) (hK : K ∈ T) : (N.filter (fun u => u ∈ K)).card = 2 := by
      obtain ⟨hc, hvK⟩ := mem_filter.mp hK
      have hk := mem_cliqueFinset_iff.mp hc
      have he : N.filter (fun u => u ∈ K) = K.erase v := by
        ext y; simp only [N, mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨hk.isClique hvK h.2 h.1.symm, h.2⟩⟩
      rw [he, card_erase_of_mem hvK, hk.card_eq]
    have upper (y : Fin n) (hy : y ∈ N) : (T.filter (fun K => y ∈ K)).card ≤ (N.filter (G.Adj y)).card := by
      have hne := (mem_filter.mp hy).2.ne
      apply le_trans _ (card_image_le (s := N.filter (G.Adj y)) (f := fun z => ({v, y, z} : Finset (Fin n))))
      apply card_le_card
      intro K hK
      obtain ⟨ht, hyK⟩ := mem_filter.mp hK
      obtain ⟨hc, hvK⟩ := mem_filter.mp ht
      have hk := mem_cliqueFinset_iff.mp hc
      have hlt : ({v, y} : Finset (Fin n)).card < K.card := by rw [card_pair hne, hk.card_eq]; decide
      obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_insert, mem_singleton, not_or] at hz'
      refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        hk.isClique hvK hz (Ne.symm hz'.1)⟩, hk.isClique hyK hz (Ne.symm hz'.2)⟩, ?_⟩
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff, hvK, hyK, hz]
      · rw [hk.card_eq, card_insert_of_notMem, card_pair (Ne.symm hz'.2)]
        simp [hne, Ne.symm hz'.1]
    calc 2 * T.card = ∑ K ∈ T, (N.filter (fun y => y ∈ K)).card := by rw [sum_congr rfl link]; simp [Nat.mul_comm]
      _ = ∑ y ∈ N, (T.filter (fun K => y ∈ K)).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
      _ ≤ _ := sum_le_sum upper
  calc 6 * (G.cliqueFinset 3).card = 2 * (3 * (G.cliqueFinset 3).card) := by ring
    _ = ∑ v : Fin n, 2 * ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by rw [hsum3, mul_sum]
    _ ≤ _ := sum_le_sum fun v _ => hv_le v

private lemma sum_neighbor_deg_eq_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v : Fin n, ∑ y ∈ univ.filter (G.Adj v), (univ.filter (G.Adj y)).card =
      ∑ v : Fin n, (univ.filter (G.Adj v)).card * (univ.filter (G.Adj v)).card := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hcond : ∀ v : Fin n, (if G.Adj v y then (univ.filter (G.Adj y)).card else 0) =
      if G.Adj y v then (univ.filter (G.Adj y)).card else 0 := fun v => by rw [G.adj_comm]
  rw [sum_congr rfl (fun v _ => hcond v), ← sum_filter, sum_const, smul_eq_mul]

private lemma degree_variance_link_bound {n h : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1)
    (hcovered : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (h4n : 4 * n ≤ h * h + h + 2) :
    4 * n * n +
      (∑ v : Fin n, (univ.filter (G.Adj v)).card * (h - (univ.filter (G.Adj v)).card)) +
      (∑ v : Fin n, ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      n * (h * h + 3 * h) := by
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ =>
    weighted_bound_degsum hh h4 hd hcap hcovered h4n v
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [sum_neighbor_deg_eq_sq] at hsum
  have hvar : (∑ v : Fin n, (univ.filter (G.Adj v)).card * (h - (univ.filter (G.Adj v)).card)) +
      (∑ v : Fin n, (univ.filter (G.Adj v)).card * (univ.filter (G.Adj v)).card) =
      ∑ v : Fin n, h * (univ.filter (G.Adj v)).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have hdv : (univ.filter (G.Adj v)).card ≤ h := le_of_lt (hd v)
    zify [hdv]
    ring
  have hmul : n * (4 * n) = 4 * n * n := by ring
  have hdist : n * (h * h) + n * (3 * h) = n * (h * h + 3 * h) := by ring
  omega

private lemma degree_variance_bound {n h : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1)
    (hcovered : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (h4n : 4 * n ≤ h * h + h + 2) :
    4 * n * n +
      (∑ v : Fin n, (univ.filter (G.Adj v)).card * (h - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * (h * h + 3 * h) := by
  have h1 := degree_variance_link_bound hh h4 hd hcap hcovered h4n
  have h2 := six_triangles_le_sum_link G
  omega

-- NEW: Exact algebraic factorization gives `4 * n^2 + 6 * t(G) ≤ n * (h + 1)^2` for ALL `h ≥ 3`!
private lemma global_triangle_bound {n h : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 3 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1)
    (hcovered : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (h4n : 4 * n ≤ h * h + h + 2)
    (hwb : ∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        h * h + 3 * h) :
    4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (h + 1) * (h + 1) := by
  let B : ℕ := h * h + 3 * h - 4 * n
  have hB_ge : 2 * h - 2 ≤ B := by omega
  have hB_pos : 0 < B := by omega
  have h4n_le : 4 * n ≤ h * h + 3 * h := by omega
  have hB_def : (B : ℤ) = (h : ℤ) * (h : ℤ) + 3 * (h : ℤ) - 4 * (n : ℤ) := by
    dsimp only [B]; zify [h4n_le]
  have hpt : ∀ v : Fin n,
      (h - 1) * (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        (B - (h - 1)) * ((univ.filter (G.Adj v)).card * (h - (univ.filter (G.Adj v)).card)) := by
    intro v
    set d := (univ.filter (G.Adj v)).card
    set T := ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card
    have hdv : d < h := hd v
    have hwbv : d + T ≤ B := by have := hwb v; omega
    by_cases hd0 : d = 0
    · have hN0 : univ.filter (G.Adj v) = ∅ := card_eq_zero.mp hd0
      have hT0 : T = 0 := by simp [T, hN0]
      rw [hT0]; simp
    · by_cases hd1 : d = 1
      · obtain ⟨u, hu⟩ := card_eq_one.mp hd1
        have hT0 : T = 0 := by
          dsimp only [T]
          rw [hu, sum_singleton]
          exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
            obtain ⟨hzu, huz⟩ := mem_filter.mp hz
            rw [mem_singleton.mp hzu] at huz
            exact G.loopless.irrefl u huz)
        rw [hT0]; simp
      · by_cases hdtop : d = h - 1
        · have hsub : h - d = 1 := by omega
          rw [hsub, mul_one, hdtop]
          have hTle : T ≤ B - (h - 1) := by omega
          calc (h - 1) * T ≤ (h - 1) * (B - (h - 1)) := Nat.mul_le_mul_left _ hTle
            _ = (B - (h - 1)) * (h - 1) := mul_comm _ _
        · have hd_ge2 : 2 ≤ d := by omega
          have hd_le : d ≤ h - 2 := by omega
          have hprod : 2 * (h - 2) ≤ d * (h - d) := by
            have hdh : d ≤ h := by omega
            have h2h : 2 ≤ h := by omega
            zify [hdh, h2h] at hd_ge2 hd_le ⊢
            nlinarith
          have hTle : T ≤ B - 2 := by omega
          have hfact : (h - 1) * (B - 2) ≤ (B - (h - 1)) * (2 * (h - 2)) := by
            have h1h : 1 ≤ h := by omega
            have h2h : 2 ≤ h := by omega
            have h2B : 2 ≤ B := by omega
            have hBh : h - 1 ≤ B := by omega
            zify [h1h, h2h, h2B, hBh] at hh hB_ge ⊢
            nlinarith
          calc (h - 1) * T ≤ (h - 1) * (B - 2) := Nat.mul_le_mul_left _ hTle
            _ ≤ (B - (h - 1)) * (2 * (h - 2)) := hfact
            _ ≤ (B - (h - 1)) * (d * (h - d)) := Nat.mul_le_mul_left _ hprod
  have hsum_pt := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ => hpt v
  rw [← mul_sum, ← mul_sum] at hsum_pt
  have hdv_link := degree_variance_link_bound (by omega) h4 hd hcap hcovered h4n
  set Svar := ∑ v : Fin n, (univ.filter (G.Adj v)).card * (h - (univ.filter (G.Adj v)).card)
  set Slink := ∑ v : Fin n, ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card
  have hSsum : Svar + Slink ≤ n * B := by
    have : 4 * n * n + n * B = n * (h * h + 3 * h) := by
      zify; rw [hB_def]; ring
    omega
  have hBmul : B * Slink ≤ B * (n * (B - (h - 1))) := by
    have hBh : h - 1 ≤ B := by omega
    have h1h : 1 ≤ h := by omega
    zify [hBh, h1h] at hsum_pt hSsum ⊢
    nlinarith [show (0 : ℤ) ≤ (B : ℤ) - ((h : ℤ) - 1) by omega]
  have hSlink_le : Slink ≤ n * (B - (h - 1)) := Nat.le_of_mul_le_mul_left hBmul hB_pos
  have h6 := six_triangles_le_sum_link G
  have hfinal : 4 * n * n + n * (B - (h - 1)) = n * (h + 1) * (h + 1) := by
    zify [show h - 1 ≤ B by omega, show 1 ≤ h by omega]
    rw [hB_def]
    ring
  omega

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  calc 6 * m.choose 3 = 2 * (m.choose (2 + 1) * (2 + 1)) := by ring
    _ = m.choose (1 + 1) * (1 + 1) * (m - 2) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_one_right]

-- Universal KNS(2 * h) polynomial corollary beating 0.25 H^2 down to 0.229 H^2!
private lemma kns_universal_poly {n h : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 3 ≤ h) (h2h : 2 * h ≤ n)
    (hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (h - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card)
    (hglob : 4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (h + 1) * (h + 1)) :
    (13 * h + 27) * (n - 1) * (n - 2) + 4 * n * ((2 * h) * (2 * h - 1) * (2 * h - 2)) ≤
      (h + 1) * (h + 1) * ((2 * h) * (2 * h - 1) * (2 * h - 2)) := by
  let t0 := (13 * h + 32) / 6
  have ht0_spec : ∀ t, 20 * (2 * h) ≤ 27 * (h - 1) + 6 * t → t0 ≤ t := fun t ht => by omega
  have hk := hkns (2 * h) t0 (by omega) h2h ht0_spec
  have ht0_ge : 13 * h + 27 ≤ 6 * t0 := by omega
  have hsn := six_mul_choose_three n
  have hsm := six_mul_choose_three (2 * h)
  have hn_pos : 0 < n := by omega
  have hmul : (13 * h + 27) * (n * (n - 1) * (n - 2)) ≤
      ((2 * h) * (2 * h - 1) * (2 * h - 2)) * (6 * (G.cliqueFinset 3).card) := by
    calc (13 * h + 27) * (n * (n - 1) * (n - 2))
        ≤ (6 * t0) * (n * (n - 1) * (n - 2)) := Nat.mul_le_mul_right _ ht0_ge
      _ = 6 * 6 * (t0 * n.choose 3) := by rw [← hsn]; ring
      _ ≤ 6 * 6 * ((2 * h).choose 3 * (G.cliqueFinset 3).card) := Nat.mul_le_mul_left _ hk
      _ = (6 * (2 * h).choose 3) * (6 * (G.cliqueFinset 3).card) := by ring
      _ = ((2 * h) * (2 * h - 1) * (2 * h - 2)) * (6 * (G.cliqueFinset 3).card) := by rw [hsm]
  have hcomb : n * ((13 * h + 27) * (n - 1) * (n - 2) + 4 * n * ((2 * h) * (2 * h - 1) * (2 * h - 2))) ≤
      n * ((h + 1) * (h + 1) * ((2 * h) * (2 * h - 1) * (2 * h - 2))) := by
    have hmul2 := Nat.mul_le_mul_left ((2 * h) * (2 * h - 1) * (2 * h - 2)) hglob
    nlinarith
  exact Nat.le_of_mul_le_mul_left hcomb hn_pos

end LocalDegreeVariance

/- ============================================================================
   Part 3: Shearer's 1983 Triangle-Free Independence Bound (`Shearer1983`)
   ============================================================================ -/
namespace Shearer1983

open Finset SimpleGraph MeasureTheory intervalIntegral
open scoped Classical BigOperators

private noncomputable def shearerF (x : ℝ) : ℝ :=
  if x = 0 then 1
  else if x = 1 then 1 / 2
  else (x * Real.log x - x + 1) / (x - 1) ^ 2

private noncomputable def shearerF' (x : ℝ) : ℝ :=
  if x = 1 then -(1 : ℝ) / 6
  else (-(x + 1) * Real.log x + 2 * (x - 1)) / (x - 1) ^ 3

private lemma denom_pos {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - t + t * x := by
  by_cases ht : t = 0
  · subst ht; linarith
  · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have : 0 < t * x := mul_pos ht' hx
    linarith

private lemma shearerF_eq_integral {x : ℝ} (hx : 0 < x) :
    shearerF x = ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + t * x) := by
  by_cases hx1 : x = 1
  · subst hx1
    simp only [shearerF, one_ne_zero, ↓reduceIte, mul_one, sub_add_cancel, div_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - t) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
        norm_num
      exact h1.sub h2
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) - t) (Set.uIcc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    norm_num
  · simp only [shearerF, ne_of_gt hx, hx1, ↓reduceIte]
    have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    let F : ℝ → ℝ := fun t => (x * Real.log (1 - t + t * x) - (x - 1) * t) / (x - 1) ^ 2
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - t) / (1 - t + t * x)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hdpos : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
      have hdne : 1 - t + t * x ≠ 0 := ne_of_gt hdpos
      have hlin : HasDerivAt (fun t : ℝ => 1 - t + t * x) (x - 1) t := by
        have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => t * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        exact (h1.add h2).congr_deriv (by ring)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t + t * x)) ((x - 1) / (1 - t + t * x)) t :=
        hlin.log hdne
      have hnum : HasDerivAt (fun t : ℝ => x * Real.log (1 - t + t * x) - (x - 1) * t)
          (x * ((x - 1) / (1 - t + t * x)) - (x - 1)) t := by
        have h3 : HasDerivAt (fun t : ℝ => (x - 1) * t) (x - 1) t := by
          simpa using (hasDerivAt_id t).const_mul (x - 1)
        exact (hlog.const_mul x).sub h3
      refine (hnum.div_const ((x - 1) ^ 2)).congr_deriv ?_
      rw [div_eq_div_iff (pow_ne_zero 2 hne) hdne]
      calc (x * ((x - 1) / (1 - t + t * x)) - (x - 1)) * (1 - t + t * x)
          = x * ((x - 1) / (1 - t + t * x) * (1 - t + t * x)) - (x - 1) * (1 - t + t * x) := by ring
        _ = x * (x - 1) - (x - 1) * (1 - t + t * x) := by rw [div_mul_cancel₀ _ hdne]
        _ = (1 - t) * (x - 1) ^ 2 := by ring
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) / (1 - t + t * x)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn ?_ ?_
      · exact ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
      · intro t ht; exact ne_of_gt (denom_pos hx ht.1 ht.2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [F]
    field_simp [hne]
    ring

private lemma shearerF'_eq_integral {x : ℝ} (hx : 0 < x) :
    shearerF' x = ∫ t in (0 : ℝ)..1, -(t * (1 - t)) / (1 - t + t * x) ^ 2 := by
  by_cases hx1 : x = 1
  · subst hx1
    simp only [shearerF', ↓reduceIte, mul_one, sub_add_cancel, one_pow, div_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(t ^ 2 / 2 - t ^ 3 / 3)) (-(t * (1 - t))) t := fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
        norm_num
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 3).congr_deriv ?_
        norm_num
      exact (h1.sub h2).neg.congr_deriv (by ring)
    have hcont : ContinuousOn (fun t : ℝ => -(t * (1 - t))) (Set.uIcc 0 1) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).neg.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  · simp only [shearerF', hx1, ↓reduceIte]
    have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    let Gf : ℝ → ℝ := fun t =>
      ((1 - t + t * x) - (x + 1) * Real.log (1 - t + t * x) - x * (1 - t + t * x)⁻¹) / (x - 1) ^ 3
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt Gf (-(t * (1 - t)) / (1 - t + t * x) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hdpos : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
      have hdne : 1 - t + t * x ≠ 0 := ne_of_gt hdpos
      have hlin : HasDerivAt (fun t : ℝ => 1 - t + t * x) (x - 1) t := by
        have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => t * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        exact (h1.add h2).congr_deriv (by ring)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t + t * x)) ((x - 1) / (1 - t + t * x)) t :=
        hlin.log hdne
      have hinv : HasDerivAt (fun t : ℝ => x * (1 - t + t * x)⁻¹)
          (-(x * (x - 1)) / (1 - t + t * x) ^ 2) t :=
        ((hlin.inv hdne).const_mul x).congr_deriv (by ring)
      have hnum := (hlin.sub (hlog.const_mul (x + 1))).sub hinv
      refine (hnum.div_const ((x - 1) ^ 3)).congr_deriv ?_
      have hden2 : (1 - t + t * x) ^ 2 ≠ 0 := pow_ne_zero 2 hdne
      rw [div_eq_div_iff (pow_ne_zero 3 hne) hden2]
      calc (x - 1 - (x + 1) * ((x - 1) / (1 - t + t * x)) - -(x * (x - 1)) / (1 - t + t * x) ^ 2) *
              (1 - t + t * x) ^ 2
          = (x - 1) * (1 - t + t * x) ^ 2 -
            (x + 1) * ((x - 1) / (1 - t + t * x) * (1 - t + t * x)) * (1 - t + t * x) -
            (-(x * (x - 1)) / (1 - t + t * x) ^ 2 * (1 - t + t * x) ^ 2) := by ring
        _ = (x - 1) * (1 - t + t * x) ^ 2 - (x + 1) * (x - 1) * (1 - t + t * x) - -(x * (x - 1)) := by
            rw [div_mul_cancel₀ _ hdne, div_mul_cancel₀ _ hden2]
        _ = -(t * (1 - t)) * (x - 1) ^ 3 := by ring
    have hcont : ContinuousOn (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn ?_ ?_
      · exact (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
      · intro t ht; exact pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [Gf]
    field_simp [hne, ne_of_gt hx]
    ring

private lemma shearerF'_nonpos {x : ℝ} (hx : 0 < x) : shearerF' x ≤ 0 := by
  rw [shearerF'_eq_integral hx]
  have hint : IntervalIntegrable (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn
      (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2)))
  calc ∫ t in (0 : ℝ)..1, -(t * (1 - t)) / (1 - t + t * x) ^ 2
      ≤ ∫ _t in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint intervalIntegrable_const
          fun t ht => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))) (sq_nonneg _)
    _ = 0 := by simp

private lemma shearerF_convex_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    shearerF x + shearerF' x * (y - x) ≤ shearerF y := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [shearerF_eq_integral hx, shearerF'_eq_integral hx]
    simp only [shearerF, ↓reduceIte, zero_sub, mul_neg]
    have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * x)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hx ht.1 ht.2))
    have hint2 : IntervalIntegrable (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn
        (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2)))
    have hmul : (∫ t in (0 : ℝ)..1, -(t * (1 - t)) / (1 - t + t * x) ^ 2) * x =
        ∫ t in (0 : ℝ)..1, (-(t * (1 - t)) / (1 - t + t * x) ^ 2) * x := by
      rw [intervalIntegral.integral_mul_const]
    rw [← sub_eq_add_neg, hmul, ← intervalIntegral.integral_sub hint1 (hint2.mul_const x)]
    calc ∫ t in (0 : ℝ)..1, ((1 - t) / (1 - t + t * x) - -(t * (1 - t)) / (1 - t + t * x) ^ 2 * x)
        ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
            (hint1.sub (hint2.mul_const x)) intervalIntegrable_const fun t ht => by
            have hd : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
            have hne : 1 - t + t * x ≠ 0 := ne_of_gt hd
            have hdiff : (1 : ℝ) - ((1 - t) / (1 - t + t * x) - (-(t * (1 - t)) / (1 - t + t * x) ^ 2) * x) =
                (t * x) ^ 2 / (1 - t + t * x) ^ 2 := by
              field_simp [hne]; ring
            have hnn : 0 ≤ (t * x) ^ 2 / (1 - t + t * x) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
      _ = 1 := by simp
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    rw [shearerF_eq_integral hx, shearerF'_eq_integral hx, shearerF_eq_integral hypos]
    have hintx : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * x)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hx ht.1 ht.2))
    have hinty : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * y)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hypos ht.1 ht.2))
    have hintd : IntervalIntegrable (fun t : ℝ => -(t * (1 - t)) / (1 - t + t * x) ^ 2) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div ((continuous_id.mul (continuous_const.sub continuous_id)).neg).continuousOn
        (((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).pow 2).continuousOn
        (fun t ht => pow_ne_zero 2 (ne_of_gt (denom_pos hx ht.1 ht.2)))
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hintx (hintd.mul_const _)]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hintx.add (hintd.mul_const _)) hinty
    intro t ht
    have hdx : 0 < 1 - t + t * x := denom_pos hx ht.1 ht.2
    have hdy : 0 < 1 - t + t * y := denom_pos hypos ht.1 ht.2
    have hdiff : (1 - t) / (1 - t + t * y) -
        ((1 - t) / (1 - t + t * x) + -(t * (1 - t)) / (1 - t + t * x) ^ 2 * (y - x)) =
        (1 - t) * (t * (y - x)) ^ 2 / ((1 - t + t * y) * (1 - t + t * x) ^ 2) := by
      field_simp [ne_of_gt hdx, ne_of_gt hdy]; ring
    have hnn : 0 ≤ (1 - t) * (t * (y - x)) ^ 2 / ((1 - t + t * y) * (1 - t + t * x) ^ 2) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)) (mul_nonneg (le_of_lt hdy) (sq_nonneg _))
    linarith

private lemma shearerF_ode {x : ℝ} (hx : 0 < x) :
    (x + 1) * shearerF x + (x ^ 2 - x) * shearerF' x = 1 := by
  by_cases hx1 : x = 1
  · subst hx1; simp [shearerF, shearerF']; norm_num
  · have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    simp only [shearerF, shearerF', ne_of_gt hx, hx1, ↓reduceIte]
    field_simp [hne]
    ring

private lemma shearerF_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : shearerF y ≤ shearerF x := by
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; exact le_rfl
    · have hypos : 0 < y := lt_of_le_of_ne hxy (Ne.symm hy0)
      rw [shearerF_eq_integral hypos]
      simp only [shearerF, ↓reduceIte]
      have hinty : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * y)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
          ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
          (fun t ht => ne_of_gt (denom_pos hypos ht.1 ht.2))
      calc ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + t * y)
          ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hinty intervalIntegrable_const fun t ht => by
              have hd : 0 < 1 - t + t * y := denom_pos hypos ht.1 ht.2
              rw [div_le_one hd]
              have : 0 ≤ t * y := mul_nonneg ht.1 (le_of_lt hypos)
              linarith
        _ = 1 := by simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    rw [shearerF_eq_integral hxpos, shearerF_eq_integral hypos]
    have hintx : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * x)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hxpos ht.1 ht.2))
    have hinty : IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + t * y)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
        ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)).continuousOn
        (fun t ht => ne_of_gt (denom_pos hypos ht.1 ht.2))
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hinty hintx
    intro t ht
    have hdx : 0 < 1 - t + t * x := denom_pos hxpos ht.1 ht.2
    have hle : 1 - t + t * x ≤ 1 - t + t * y := by nlinarith [ht.1]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) hdx hle

private noncomputable def deg {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

private noncomputable def total {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ x ∈ S, deg G S x

private noncomputable def rest {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

private lemma rest_size {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {x : V} (hx : x ∈ S) : (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬ G.Adj x y)).erase x := by
    ext y; simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬ G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]; omega

private lemma rest_total {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) + 2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1 : ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬ G.Adj x y
  have deg_sum (T : Finset V) (u : V) : deg G T u = ∑ y ∈ T, if G.Adj u y then 1 else 0 := by
    simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬ (G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬ G.Adj x z := fun hz => hind ⟨hxy, hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl fun y _ => sum_congr (s₁ := S) rfl fun z _ => point y z
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2 * deg G S x * deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl fun x _ => rest_total G S tri x
  have deg_sum (T : Finset V) (u : V) : deg G T u = ∑ y ∈ T, if G.Adj u y then 1 else 0 := by
    simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs

private theorem shearer_indep_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧
        (S.card : ℝ) * shearerF ((total G S : ℝ) / (S.card : ℝ)) ≤ (I.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hSm
    by_cases hm0 : m = 0
    · subst hm0
      have hS0 : S = ∅ := card_eq_zero.mp hSm
      subst hS0
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
    by_cases hW0 : total G S = 0
    · refine ⟨S, Subset.rfl, ?_, ?_⟩
      · intro a ha b hb hab hadj
        have hpos : 0 < deg G S a := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩⟩
        have hle : deg G S a ≤ total G S := single_le_sum (f := deg G S) (fun _ _ => Nat.zero_le _) ha
        omega
      · simp [hW0, shearerF]
    have hWpos : (0 : ℝ) < (total G S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
    let dbar : ℝ := (total G S : ℝ) / (m : ℝ)
    have hdbar_pos : 0 < dbar := div_pos hWpos hmR
    let Inds : Finset (Finset V) := S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    have hIndsNe : Inds.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
    obtain ⟨Imax, hImax_mem, hImax_max⟩ := exists_max_image Inds Finset.card hIndsNe
    have hImax_sub : Imax ⊆ S := mem_powerset.mp (mem_filter.mp hImax_mem).1
    have hImax_ind : G.IsIndepSet (Imax : Set V) := (mem_filter.mp hImax_mem).2
    refine ⟨Imax, hImax_sub, hImax_ind, ?_⟩
    have hv_bound : ∀ v ∈ S,
        1 + ((rest G S v).card : ℝ) * shearerF dbar +
          shearerF' dbar * ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) ≤
        (Imax.card : ℝ) := by
      intro v hv
      have hsz := rest_size G S hv
      have hlt : (rest G S v).card < m := by omega
      obtain ⟨J, hJsub, hJind, hJcard⟩ := ih (rest G S v).card hlt (rest G S v) rfl
      have hvNotJ : v ∉ J := fun hvJ => (mem_filter.mp (hJsub hvJ)).2.1 rfl
      have hJsubS : J ⊆ S := hJsub.trans (filter_subset _ _)
      have hins_ind : G.IsIndepSet ((insert v J : Finset V) : Set V) := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
        · exact (hab rfl).elim
        · exact (mem_filter.mp (hJsub hbJ)).2.2
        · exact fun h => (mem_filter.mp (hJsub haJ)).2.2 h.symm
        · exact hJind haJ hbJ hab
      have hle_max : (insert v J).card ≤ Imax.card :=
        hImax_max (insert v J) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hJsubS), hins_ind⟩)
      rw [card_insert_of_notMem hvNotJ] at hle_max
      have h1J : (1 : ℝ) + (J.card : ℝ) ≤ (Imax.card : ℝ) := by exact_mod_cast (show 1 + J.card ≤ Imax.card by omega)
      by_cases hrv0 : (rest G S v).card = 0
      · have htv0 : total G (rest G S v) = 0 := by
          have : rest G S v = ∅ := card_eq_zero.mp hrv0
          simp [this, total]
        simp only [hrv0, htv0, Nat.cast_zero, zero_mul, sub_zero, mul_zero, add_zero]
        linarith [Nat.cast_nonneg (α := ℝ) J.card]
      · have hrvR : (0 : ℝ) < ((rest G S v).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrv0)
        let dv : ℝ := (total G (rest G S v) : ℝ) / ((rest G S v).card : ℝ)
        have hdv_nn : 0 ≤ dv := div_nonneg (Nat.cast_nonneg _) (le_of_lt hrvR)
        have htan := shearerF_convex_tangent hdbar_pos hdv_nn
        have hmul := mul_le_mul_of_nonneg_left htan (le_of_lt hrvR)
        have hsimp : ((rest G S v).card : ℝ) * (shearerF dbar + shearerF' dbar * (dv - dbar)) =
            ((rest G S v).card : ℝ) * shearerF dbar +
              shearerF' dbar * ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) := by
          dsimp only [dv]; field_simp [ne_of_gt hrvR]
        rw [hsimp] at hmul
        linarith
    have hsum := sum_le_sum hv_bound
    rw [sum_const, nsmul_eq_mul, hSm] at hsum
    have hsum_nv : ∑ v ∈ S, ((rest G S v).card : ℝ) = (m : ℝ) * ((m : ℝ) - 1 - dbar) := by
      have hpt : ∀ v ∈ S, ((rest G S v).card : ℝ) = (m : ℝ) - 1 - (deg G S v : ℝ) := fun v hv => by
        have hsz := rest_size G S hv
        have : ((rest G S v).card : ℝ) + (deg G S v : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : (rest G S v).card + deg G S v + 1 = m)
        linarith
      rw [sum_congr rfl hpt]
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hSm]
      have htot : ∑ v ∈ S, (deg G S v : ℝ) = (total G S : ℝ) := by simp [total]
      rw [htot]
      dsimp only [dbar]; field_simp [ne_of_gt hmR]
    have hsum_tv : ∑ v ∈ S, (total G (rest G S v) : ℝ) =
        (m : ℝ) * (total G S : ℝ) - 2 * ∑ v ∈ S, ((deg G S v : ℝ) * (deg G S v : ℝ)) := by
      have hnat := sum_rest_total G S tri
      have hR : (∑ x ∈ S, (2 * (deg G S x : ℝ) * (deg G S x : ℝ) + (total G (rest G S x) : ℝ))) =
          (m : ℝ) * (total G S : ℝ) := by
        rw [← hSm]; exact_mod_cast hnat
      have hR' : (∑ x ∈ S, (2 * ((deg G S x : ℝ) * (deg G S x : ℝ)) + (total G (rest G S x) : ℝ))) =
          (m : ℝ) * (total G S : ℝ) := by
        simpa [mul_assoc] using hR
      rw [sum_add_distrib, ← mul_sum] at hR'
      linarith
    have hcs : (m : ℝ) * dbar ^ 2 ≤ ∑ v ∈ S, (deg G S v : ℝ) * (deg G S v : ℝ) := by
      have hnn : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, ((deg G S a : ℝ) - (deg G S b : ℝ)) ^ 2 :=
        sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
      have hexp : ∑ a ∈ S, ∑ b ∈ S, ((deg G S a : ℝ) - (deg G S b : ℝ)) ^ 2 =
          2 * ((m : ℝ) * (∑ a ∈ S, (deg G S a : ℝ) * (deg G S a : ℝ)) -
               (∑ a ∈ S, (deg G S a : ℝ)) * (∑ a ∈ S, (deg G S a : ℝ))) := by
        have hpt : ∀ a b, ((deg G S a : ℝ) - (deg G S b : ℝ)) ^ 2 =
            (deg G S a : ℝ) * (deg G S a : ℝ) + (deg G S b : ℝ) * (deg G S b : ℝ) -
            2 * ((deg G S a : ℝ) * (deg G S b : ℝ)) := fun a b => by ring
        simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hSm, ← mul_sum, ← sum_mul]
        ring
      have htot : ∑ a ∈ S, (deg G S a : ℝ) = (m : ℝ) * dbar := by
        have : ∑ a ∈ S, (deg G S a : ℝ) = (total G S : ℝ) := by simp [total]
        rw [this]; dsimp only [dbar]; field_simp [ne_of_gt hmR]
      rw [htot] at hexp
      have hge : (m : ℝ) * ((m : ℝ) * dbar ^ 2) ≤ (m : ℝ) * ∑ a ∈ S, (deg G S a : ℝ) * (deg G S a : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_left hge hmR
    have hsum_diff : ∑ v ∈ S, ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) ≤
        -((m : ℝ) * (dbar ^ 2 - dbar)) := by
      rw [sum_sub_distrib, ← sum_mul, hsum_tv, hsum_nv]
      have htot : (total G S : ℝ) = (m : ℝ) * dbar := by dsimp only [dbar]; field_simp [ne_of_gt hmR]
      rw [htot]
      nlinarith
    have hf'_nonpos := shearerF'_nonpos hdbar_pos
    have hterm2 : -((m : ℝ) * (dbar ^ 2 - dbar)) * shearerF' dbar ≤
        shearerF' dbar * ∑ v ∈ S, ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) := by
      nlinarith
    have hsum_lhs : ∑ v ∈ S, (1 + ((rest G S v).card : ℝ) * shearerF dbar +
          shearerF' dbar * ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar)) =
        (m : ℝ) + (m : ℝ) * ((m : ℝ) - 1 - dbar) * shearerF dbar +
          shearerF' dbar * ∑ v ∈ S, ((total G (rest G S v) : ℝ) - ((rest G S v).card : ℝ) * dbar) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hSm, mul_one, ← sum_mul, ← mul_sum, hsum_nv]
    rw [hsum_lhs] at hsum
    have hode := shearerF_ode hdbar_pos
    have hfinal : (m : ℝ) * ((m : ℝ) * shearerF dbar) ≤ (m : ℝ) * (Imax.card : ℝ) := by
      nlinarith
    have hdiv := le_of_mul_le_mul_left hfinal hmR
    rwa [hSm]

private theorem shearer_H_ge {n k : ℕ} (hk : 3 ≤ k)
    (hn : ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) ^ 2 <
      (n : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) + 1)) :
    k ≤ Erdos151.H n := by
  apply le_csSup
  · refine ⟨n, ?_⟩
    intro m hm
    obtain ⟨I, hI⟩ := hm ⊥ (by simp)
    rw [← hI.card_eq]; exact le_trans (card_le_univ I) (by simp)
  · intro G tri
    by_contra hno
    have hlt_k : ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card < k := by
      intro I hI
      by_contra! hge
      obtain ⟨J, hJI, hJc⟩ := exists_subset_card_eq hge
      exact hno ⟨J, hI.mono (by simpa using hJI), hJc⟩
    have hdeg_le : ∀ v : Fin n, deg G univ v ≤ k - 1 := fun v => by
      have hind : G.IsIndepSet ((univ.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)) :=
        (G.isIndepSet_neighborSet_of_triangleFree tri v).mono fun _ h => (mem_filter.mp h).2
      have := hlt_k _ hind
      dsimp only [deg]
      omega
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; simp at hn
      have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
      have h2 : (0 : ℝ) < (((k - 1 : ℕ) : ℝ) - 1) ^ 2 := by
        have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
        nlinarith
      nlinarith
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have htot_le : (total G univ : ℝ) ≤ (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hnat : total G univ ≤ n * (k - 1) := by
        calc total G univ = ∑ v : Fin n, deg G univ v := rfl
          _ ≤ ∑ _v : Fin n, (k - 1) := sum_le_sum fun v _ => hdeg_le v
          _ = n * (k - 1) := by simp
      exact_mod_cast hnat
    have hdbar_le : (total G univ : ℝ) / (n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hnR).mpr (by linarith)
    obtain ⟨I, _, hIind, hIcard⟩ := shearer_indep_subset G tri n univ (by simp)
    rw [card_univ, Fintype.card_fin] at hIcard
    have hant := shearerF_antitone (div_nonneg (Nat.cast_nonneg _) (le_of_lt hnR)) hdbar_le
    have hI_le : (I.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have := hlt_k I hIind
      exact_mod_cast (show I.card ≤ k - 1 by omega)
    have hmul : (n : ℝ) * shearerF ((k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hant (le_of_lt hnR)) (hIcard.trans hI_le)
    have hk0 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      linarith
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 1 := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      linarith
    simp only [shearerF, hk0, hk1, ↓reduceIte] at hmul
    have hsq_pos : 0 < (((k - 1 : ℕ) : ℝ) - 1) ^ 2 := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ hsq_pos] at hmul
    linarith

private theorem shearer_n_bound {n : ℕ} (hH : 2 ≤ Erdos151.H n) :
    (n : ℝ) * ((Erdos151.H n : ℝ) * Real.log (Erdos151.H n : ℝ) - (Erdos151.H n : ℝ) + 1) ≤
      (Erdos151.H n : ℝ) * ((Erdos151.H n : ℝ) - 1) ^ 2 := by
  by_contra! hgt
  have hge := shearer_H_ge (n := n) (k := Erdos151.H n + 1) (by omega) (by simpa using hgt)
  omega

end Shearer1983

end

open Finset SimpleGraph
open scoped Classical BigOperators

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 27`, now restricted to the 5-order
window `172 ≤ n ≤ 176` (`H(n) = 25` and `H(n) = 26` are 100% unconditionally closed, `n ≤ 171`
eliminated via `(H_25 ⊔ H_25 ⊔ C_5 ⊔ K_2) × Fin 3`, and `n ≥ 177` eliminated via
`4 * n^2 + 6 * t(G) ≤ n * 784` + KNS `27/7/6`). -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 27 → 172 ≤ n → n ≤ 176 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 27) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 27 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 26 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 810) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * 784) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (27 - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * 810) →
    cliqueTransversalNumber G ≤ n - 27

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 28`, now restricted to the 9-order
window `181 ≤ n ≤ 189` (`n ≤ 180` eliminated via `(H_25 ⊔ H_25 ⊔ C_5 ⊔ C_5) × Fin 3` and
`n ≥ 190` eliminated via `4 * n^2 + 6 * t(G) ≤ n * 841` + KNS `27/7/6`). -/
def H2 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 28 → 181 ≤ n → n ≤ 189 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 28) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 28 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 27 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 868) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * 841) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (28 - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * 868) →
    cliqueTransversalNumber G ≤ n - 28

/-- Residual pure-triangle `K_4`-free graphs at `29 ≤ Erdos151.H n`, strengthened simultaneously for
ALL `H ≥ 29` with the degree-variance bound, `4 * n^2 + 6 * t(G) ≤ n * (H + 1)^2`, the explicit
`0.229 H^2` KNS polynomial bound, and Shearer's 1983 `(1 + o(1)) H^2 / log H` bound. -/
def H3 : Prop :=
  ∀ (n : ℕ), 29 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (4 * n ≤ Erdos151.H n * Erdos151.H n + Erdos151.H n + 2) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        Erdos151.H n * Erdos151.H n + 3 * Erdos151.H n) →
    (4 * n * n + (∑ v : Fin n, (univ.filter (G.Adj v)).card * (Erdos151.H n - (univ.filter (G.Adj v)).card)) +
      6 * (G.cliqueFinset 3).card ≤ n * (Erdos151.H n * Erdos151.H n + 3 * Erdos151.H n)) →
    (4 * n * n + 6 * (G.cliqueFinset 3).card ≤ n * (Erdos151.H n + 1) * (Erdos151.H n + 1)) →
    ((13 * Erdos151.H n + 27) * (n - 1) * (n - 2) +
      4 * n * ((2 * Erdos151.H n) * (2 * Erdos151.H n - 1) * (2 * Erdos151.H n - 2)) ≤
        (Erdos151.H n + 1) * (Erdos151.H n + 1) *
          ((2 * Erdos151.H n) * (2 * Erdos151.H n - 1) * (2 * Erdos151.H n - 2))) →
    ((n : ℝ) * ((Erdos151.H n : ℝ) * Real.log (Erdos151.H n : ℝ) - (Erdos151.H n : ℝ) + 1) ≤
      (Erdos151.H n : ℝ) * ((Erdos151.H n : ℝ) - 1) ^ 2) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h27 h28 hge29 n hH25 G h4 hdeg hcod hcovered hfolk htau2 hkns h4n hwb
  by_contra hfail
  have hcap : ∀ U, LocalDegreeVariance.Free G U → U.card ≤ Erdos151.H n - 1 := fun U hU => by
    have htr := LocalDegreeVariance.hit hU hcovered
    omega
  have hvar := LocalDegreeVariance.degree_variance_bound (by omega) h4 hdeg hcap hcovered h4n
  have hglob := LocalDegreeVariance.global_triangle_bound (by omega) h4 hdeg hcap hcovered h4n hwb
  have h2h := Ramsey3Side.two_mul_H_le (n := n) (by omega)
  have hpoly := LocalDegreeVariance.kns_universal_poly (by omega) h2h hkns hglob
  have hsh := Shearer1983.shearer_n_bound (n := n) (by omega)
  by_cases hEq25 : Erdos151.H n = 25
  · have h157 := Ramsey3Side.R325_ge_157 hEq25
    rw [hEq25] at hpoly
    have hmul : (13 * 25 + 27) * 156 * 155 ≤ (13 * 25 + 27) * (n - 1) * (n - 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega
  · by_cases hEq26 : Erdos151.H n = 26
    · have h166 := Ramsey3Side.R326_ge_166 hEq26
      rw [hEq26] at hpoly
      have hmul : (13 * 26 + 27) * 165 * 164 ≤ (13 * 26 + 27) * (n - 1) * (n - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      omega
    · by_cases hEq27 : Erdos151.H n = 27
      · have h172 := Ramsey3Side.R327_ge_172 hEq27
        have h176 : n ≤ 176 := by
          by_contra! hgt
          rw [hEq27] at hpoly
          have hmul : (13 * 27 + 27) * 176 * 175 ≤ (13 * 27 + 27) * (n - 1) * (n - 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
          omega
        have hgoal := h27 n hEq27 h172 h176 G h4
          (fun v => by have := hdeg v; omega) hcod hcovered hfolk
          (fun h => htau2 (by omega))
          (fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)))
          (fun v => by have := hwb v; rw [hEq27] at this; omega)
          (by rw [hEq27] at hglob; omega)
          (by rw [hEq27] at hvar; omega)
        rw [hEq27] at hfail
        exact hfail hgoal
      · by_cases hEq28 : Erdos151.H n = 28
        · have h181 := Ramsey3Side.R328_ge_181 hEq28
          have h189 : n ≤ 189 := by
            by_contra! hgt
            rw [hEq28] at hpoly
            have hmul : (13 * 28 + 27) * 189 * 188 ≤ (13 * 28 + 27) * (n - 1) * (n - 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
            omega
          have hgoal := h28 n hEq28 h181 h189 G h4
            (fun v => by have := hdeg v; omega) hcod hcovered hfolk
            (fun h => htau2 (by omega))
            (fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)))
            (fun v => by have := hwb v; rw [hEq28] at this; omega)
            (by rw [hEq28] at hglob; omega)
            (by rw [hEq28] at hvar; omega)
          rw [hEq28] at hfail
          exact hfail hgoal
        · exact hfail (hge29 n (by omega) G h4 hdeg hcod hcovered hfolk htau2 hkns h4n hwb hvar hglob hpoly hsh)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
