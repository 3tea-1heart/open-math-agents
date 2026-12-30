import OMAReductions.R_opg_erdos_szekeres_conjecture_R3

/-!
A rank obstruction on triples of lattice points.

Fix the lexicographically first vertex a. Read the remaining vertices in
increasing angular order about a. A state records a and the last two
vertices b,c. A new point d must advance in angle and make a left turn
at c. The determinant identities below show why these two local tests
suffice to extend the entire convex chain.

If the required polygon is absent, the largest chain ending at each
state gives a bounded integer rank strictly increasing on every transition.
The residual problems concern only these local inequalities. The descent
step permits a completely new assignment on the smaller configuration.
-/

namespace LatticeFanRanks

open OMA.S_opg_erdos_szekeres_conjecture Finset

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

private def D (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def RightOf (a b : Pt) : Prop :=
  a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)

private def Ranked (Z : Finset Pt) (m : ℕ) : Prop :=
  ∃ r : Pt → Pt → Pt → ℕ,
    ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, RightOf a b → RightOf a c → 0 < D a b c →
      3 ≤ r a b c ∧ r a b c ≤ m ∧
      ∀ d ∈ Z, RightOf a d → 0 < D a c d → 0 < D b c d → r a b c < r a c d

private def Grid (Z : Finset Pt) : Prop :=
  IsGeneralPosition Z ∧ ∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k

private theorem flip (a b c : Pt) : D a c b = -D a b c := by unfold D; ring

private theorem trans {a x y z : Pt} (hx : RightOf a x) (hy : RightOf a y)
    (hz : RightOf a z) (h : 0 < D a x y) (g : 0 < D a y z) : 0 < D a x z := by
  have hxl : 0 ≤ x 0 - a 0 := sub_nonneg.mpr (hx.elim le_of_lt (fun e => e.1.le))
  have hzl : 0 ≤ z 0 - a 0 := sub_nonneg.mpr (hz.elim le_of_lt (fun e => e.1.le))
  have hyl : 0 < y 0 - a 0 := by
    rcases hy with hy | ⟨he, ht⟩
    · exact sub_pos.mpr hy
    unfold D at g
    rw [← he, sub_self, zero_mul] at g
    linarith [mul_nonneg (sub_nonneg.mpr ht.le) hzl]
  have eq : D a x z * (y 0 - a 0) = D a x y * (z 0 - a 0) + D a y z * (x 0 - a 0) := by
    unfold D
    ring
  apply pos_of_mul_pos_left _ hyl.le
  rw [eq]
  rcases lt_or_eq_of_le hxl with ht | he
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h.le hzl) (mul_pos g ht)
  · have hx' := hx.resolve_left (by linarith)
    unfold D at h
    rw [← he, zero_mul] at h
    linarith [mul_pos (sub_pos.mpr hx'.2) hyl]

/-- Propagate a turn across the middle ray. -/
private theorem propagate {a x y c d : Pt} (hyc : 0 < D a y c)
    (hxy : 0 < D a x y) (hyd : 0 < D a y d)
    (h₁ : 0 < D x y c) (h₂ : 0 < D y c d) : 0 < D x y d := by
  have eq : D x y d * D a y c = D x y c * D a y d + D y c d * D a x y := by
    unfold D
    ring
  exact pos_of_mul_pos_left (eq.symm ▸ add_pos (mul_pos h₁ hyd) (mul_pos h₂ hxy) :
    0 < D x y d * D a y c) hyc.le

private theorem lastTurn {a x b c d : Pt} (hbc : 0 < D a b c)
    (hxc : 0 < D a x c) (hcd : 0 < D a c d)
    (h₁ : 0 < D x b c) (h₂ : 0 < D b c d) : 0 < D x c d := by
  have eq : D x c d * D a b c = D x b c * D a c d + D b c d * D a x c := by
    unfold D
    ring
  apply pos_of_mul_pos_left _ hbc.le
  rw [eq]
  exact add_pos (mul_pos h₁ hcd) (mul_pos h₂ hxc)

private def Q (a b c d : Pt) : ℝ := D a b c * D a b d * D a c d * D b c d

private theorem swap₁ (a b c d : Pt) : Q b a c d = Q a b c d := by
  have h (x : Pt) : D b a x = -D a b x := by unfold D; ring
  rw [Q, Q, h, h]
  ring

private theorem swap₂ (a b c d : Pt) : Q a c b d = Q a b c d := by
  have h : D c b d = -D b c d := by unfold D; ring
  rw [Q, Q, flip a b c, h]
  ring

private theorem swap₃ (a b c d : Pt) : Q a b d c = Q a b c d := by
  rw [Q, Q, flip a c d, flip b c d]
  ring

private theorem outside {x y z p : Pt} (hq : 0 < Q x y z p) :
    p ∉ convexHull ℝ ({x,y,z} : Set Pt) := by
  intro hp
  have hn : D x y z ≠ 0 := by
    intro h
    simp [Q, h] at hq
  have ht : 0 ≤ D x y z * D y z p ∧ 0 ≤ D x y z * D z x p ∧ 0 ≤ D x y z * D x y p :=
    (LatticeOrderType.triangle_test hn).mp hp
  have he : D z x p = -D x z p := by unfold D; ring
  rw [he] at ht
  have h := mul_nonneg (mul_nonneg ht.1 ht.2.1) ht.2.2
  have h' := mul_pos (sq_pos_of_ne_zero hn) hq
  unfold Q at h'
  linarith only [h,h']


private structure Fan (a b c : Pt) (S : Finset Pt) : Prop where
  left : b ∈ S
  last : c ∈ S
  right : ∀ x ∈ S, RightOf a x
  top : ∀ x ∈ S, x ≠ c → 0 < D a x c
  prev : ∀ x ∈ S, x ≠ c → x ≠ b → 0 < D a x b
  good : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → 0 < Q a x y z

variable {Z S : Finset Pt} {a b c d : Pt}

private theorem diff {x y z : Pt} (h : 0 < D x y z) : y ≠ z := by
  rintro rfl
  linarith [flip x y y]

private theorem base (hb : RightOf a b) (hc : RightOf a c) (h : 0 < D a b c) :
    Fan a b c {b,c} := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [hb,hc]
  · simp [h]
  · simp
  · simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) z (rfl|rfl) <;> simp

private theorem fanTurn (f : Fan a b c S) {x y : Pt} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : 0 < D a x y) (hyc : y ≠ c) : 0 < D x y c := by
  have hxc := trans (f.right x hx) (f.right y hy) (f.right c f.last) hxy (f.top y hy hyc)
  have h := f.good x hx y hy c f.last (diff hxy) (diff hxc) hyc
  exact pos_of_mul_pos_right h (mul_pos (mul_pos hxy hxc) (f.top y hy hyc)).le

private theorem advance (gp : IsGeneralPosition Z) (ha : a ∈ Z) (sub : S ⊆ Z)
    (f : Fan a b c S) (hbc : 0 < D a b c) (hd : RightOf a d)
    (hcd : 0 < D a c d) (turn : 0 < D b c d) :
    d ∉ S ∧ Fan a c d (insert d S) := by
  have top (x : Pt) (hx : x ∈ S) : 0 < D a x d := by
    by_cases eq : x = c
    · rwa [eq]
    exact trans (f.right x hx) (f.right c f.last) hd (f.top x hx eq) hcd
  have fresh : d ∉ S := fun h => diff (top d h) rfl
  have back (x : Pt) (hx : x ∈ S) (ne : x ≠ c) : 0 < D x c d := by
    by_cases e : x = b
    · rwa [e]
    exact lastTurn hbc (f.top x hx ne) hcd
      (fanTurn f hx f.left (f.prev x hx ne e) (diff hbc)) turn
  have pair (x : Pt) (hx : x ∈ S) (y : Pt) (hy : y ∈ S)
      (xy : 0 < D a x y) : 0 < Q a x y d := by
    refine mul_pos (mul_pos (mul_pos xy (top x hx)) (top y hy)) ?_
    by_cases e : y = c
    · subst y
      exact back x hx (diff xy)
    exact propagate (f.top y hy e) xy (top y hy) (fanTurn f hx hy xy e) (back y hy e)
  have good (x : Pt) (hx : x ∈ S) (y : Pt) (hy : y ∈ S) (xy : x ≠ y) :
      0 < Q a x y d := by
    have ne (u : Pt) (hu : u ∈ S) : a ≠ u := by
      rintro rfl
      have ht := f.right a hu
      simp [RightOf] at ht
    have nz : D a x y ≠ 0 := fun h => gp a ha x (sub hx) y (sub hy) (ne x hx) xy
      (ne y hy) (LatticeOrderType.collinear_of_orient_zero (ne x hx) h)
    rcases lt_or_gt_of_ne nz with neg | pos
    · rw [swap₂ a y x d]
      exact pair y hy x hx (by rw [flip a x y]; linarith)
    exact pair x hx y hy pos
  refine ⟨fresh, mem_insert_of_mem f.last, mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hd
    exact f.right x h
  · intro x hx ne
    exact top x ((mem_insert.mp hx).resolve_left ne)
  · intro x hx ne ec
    exact f.top x ((mem_insert.mp hx).resolve_left ne) ec
  · intro x hx y hy z hz xy xz yz
    by_cases h : x = d
    · subst x
      rw [swap₂ a y d z, swap₃ a y z d]
      exact good y ((mem_insert.mp hy).resolve_left xy.symm) z
        ((mem_insert.mp hz).resolve_left xz.symm) yz
    have xs := (mem_insert.mp hx).resolve_left h
    by_cases k : y = d
    · subst y
      rw [swap₃ a x z d]
      exact good x xs z ((mem_insert.mp hz).resolve_left yz.symm) xz
    have ys := (mem_insert.mp hy).resolve_left k
    rcases mem_insert.mp hz with rfl | zs
    · exact good x xs y ys xy
    exact f.good x xs y ys z zs xy xz yz


/-- All four anchored tests force the remaining test on the same five points. -/
private theorem parity {u v w t : Pt} (h₁ : 0 < Q a u v w) (h₂ : 0 < Q a u v t)
    (h₃ : 0 < Q a u w t) (h₄ : 0 < Q a v w t) : 0 < Q u v w t := by
  have eq : Q a u v w * Q a u v t * Q a u w t * Q a v w t =
      Q u v w t * (D a u v * D a u w * D a u t * D a v w * D a v t * D a w t)^2 := by
    unfold Q
    ring
  have h := mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄
  rw [eq] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

private theorem four (f : Fan a b c S) (U : Finset Pt) (sub : U ⊆ insert a S)
    (card : U.card = 4) : InConvexPosition U := by
  intro p hp inside
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp
    (show (U.erase p).card = 3 by rw [card_erase_of_mem hp, card])
  have hx : x ∈ U.erase p := by rw [eq]; simp
  have hy : y ∈ U.erase p := by rw [eq]; simp
  have hz : z ∈ U.erase p := by rw [eq]; simp
  have xp := ne_of_mem_erase hx
  have yp := ne_of_mem_erase hy
  have zp := ne_of_mem_erase hz
  rw [eq, coe_insert, coe_insert, coe_singleton] at inside
  apply outside _ inside
  have xs := mem_insert.mp (sub (mem_of_mem_erase hx))
  have ys := mem_insert.mp (sub (mem_of_mem_erase hy))
  have zs := mem_insert.mp (sub (mem_of_mem_erase hz))
  have ps := mem_insert.mp (sub hp)
  rcases xs with rfl | xs
  · exact f.good y (ys.resolve_left xy.symm) z (zs.resolve_left xz.symm) p
      (ps.resolve_left xp.symm) yz yp zp
  rcases ys with rfl | ys
  · rw [swap₁]
    exact f.good x xs z (zs.resolve_left yz.symm) p (ps.resolve_left yp.symm) xz xp zp
  rcases zs with rfl | zs
  · rw [swap₂, swap₁]
    exact f.good x xs y ys p (ps.resolve_left zp.symm) xy xp yp
  rcases ps with rfl | ps
  · rw [swap₃, swap₂, swap₁]
    exact f.good x xs y ys z zs xy xz yz
  exact parity (f.good x xs y ys z zs xy xz yz) (f.good x xs y ys p ps xy xp yp)
    (f.good x xs z zs p ps xz xp zp) (f.good y ys z zs p ps yz yp zp)

private theorem fanSmall {n : ℕ} (bad : ¬ ∃ J ⊆ Z, J.card = n ∧
    ∀ U ⊆ J, U.card = 4 → InConvexPosition U) (ha : a ∈ Z) (sub : S ⊆ Z)
    (f : Fan a b c S) : S.card + 1 < n := by
  have fresh : a ∉ S := by
    intro h
    have e := f.right a h
    simp [RightOf] at e
  by_contra! big
  obtain ⟨J,hJ,size⟩ := exists_subset_card_eq
    (show n ≤ (insert a S).card by rw [card_insert_of_notMem fresh]; exact big)
  exact bad ⟨J,hJ.trans (insert_subset ha sub),size,fun U hU => four f U (hU.trans hJ)⟩

/-- A failure produces a rank by taking the maximum length of a fan
with prescribed pivot and final edge. -/
private theorem ranks_of_failure {n : ℕ} (gp : IsGeneralPosition Z)
    (bad : ¬ ∃ J ⊆ Z, J.card = n ∧ ∀ U ⊆ J, U.card = 4 → InConvexPosition U) :
    Ranked Z (n - 1) := by
  classical
  let pool := fun a b c : Pt => Z.powerset.filter (Fan a b c)
  let rank := fun a b c : Pt => (pool a b c).sup (fun S => S.card + 1)
  refine ⟨rank, ?_⟩
  intro a ha b hb c hc rb rc bc
  have mem : ({b,c} : Finset Pt) ∈ pool a b c := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hb (singleton_subset_iff.mpr hc)), base rb rc bc⟩
  obtain ⟨S,hS,largest⟩ := exists_mem_eq_sup (pool a b c) ⟨_,mem⟩ (fun S => S.card + 1)
  obtain ⟨sZ,fan⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp sZ
  have hr : rank a b c = S.card + 1 := largest
  refine ⟨?_, ?_, ?_⟩
  · have le : ({b,c} : Finset Pt).card + 1 ≤ rank a b c :=
      le_sup (f := fun S : Finset Pt => S.card + 1) mem
    simpa [diff bc] using le
  · have bound := fanSmall bad ha sub fan
    omega
  · intro d hd rd cd turn
    obtain ⟨fresh,ext⟩ := advance gp ha sub fan bc rd cd turn
    have ins : insert d S ∈ pool a c d :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd sub),ext⟩
    have le : (insert d S).card + 1 ≤ rank a c d :=
      le_sup (f := fun S : Finset Pt => S.card + 1) ins
    rw [card_insert_of_notMem fresh] at le
    omega

private theorem descent
    (small : ∀ Z : Finset Pt, Grid Z → Z.card = 33 → ¬ Ranked Z 6)
    (step : ∀ m : ℕ, 7 ≤ m → ∀ Z : Finset Pt, Grid Z → Z.card = 2 ^ (m - 1) + 1 →
      Ranked Z m → ∃ W ⊆ Z, Z.card < 2 * W.card ∧ Ranked W (m - 1))
    (m : ℕ) (hm : 6 ≤ m) :
    ∀ Z : Finset Pt, Grid Z → Z.card = 2 ^ (m - 1) + 1 → ¬ Ranked Z m := by
  induction m, hm using Nat.le_induction with
  | base => exact small
  | succ m hm ih =>
    intro Z g size ranks
    obtain ⟨W,sub,big,lower⟩ := step (m+1) (by omega) Z g size ranks
    have exp : 2 ^ (m + 1 - 1) = 2 ^ (m - 1) * 2 := by
      rw [← pow_succ, show m - 1 + 1 = m + 1 - 1 by omega]
    rw [exp] at size
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (show 2 ^ (m-1) + 1 ≤ W.card by omega)
    have tz := hT.trans sub
    have grid : Grid T :=
      ⟨fun a ha b hb c hc => g.1 a (tz ha) b (tz hb) c (tz hc),
       fun z hz => g.2 z (tz hz)⟩
    obtain ⟨r,hr⟩ := lower
    apply ih T grid hcard
    refine ⟨r, ?_⟩
    intro a ha b hb c hc rb rc bc
    obtain ⟨lo,hi,h⟩ := hr a (hT ha) b (hT hb) c (hT hc) rb rc bc
    exact ⟨lo,hi,fun d hd => h d (hT hd)⟩

end LatticeFanRanks

namespace OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2

open OMA.S_opg_erdos_szekeres_conjecture LatticeFanRanks

/-- At the first size, four rank values cannot satisfy the transition constraints. -/
def H1 : Prop :=
  let Pt := EuclideanSpace ℝ (Fin 2)
  let D := fun a b c : Pt =>
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  let RightOf := fun a b : Pt =>
    a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)
  let Ranked := fun (Z : Finset Pt) (m : ℕ) =>
    ∃ r : Pt → Pt → Pt → ℕ,
      ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, RightOf a b → RightOf a c → 0 < D a b c →
        3 ≤ r a b c ∧ r a b c ≤ m ∧
        ∀ d ∈ Z, RightOf a d → 0 < D a c d → 0 < D b c d → r a b c < r a c d
  let Grid := fun Z : Finset Pt =>
    IsGeneralPosition Z ∧ ∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k
  ∀ Z : Finset Pt, Grid Z → Z.card = 33 → ¬ Ranked Z 6

/-- Extract just over half of the points while saving a rank level. -/
def H2 : Prop :=
  let Pt := EuclideanSpace ℝ (Fin 2)
  let D := fun a b c : Pt =>
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  let RightOf := fun a b : Pt =>
    a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)
  let Ranked := fun (Z : Finset Pt) (m : ℕ) =>
    ∃ r : Pt → Pt → Pt → ℕ,
      ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, RightOf a b → RightOf a c → 0 < D a b c →
        3 ≤ r a b c ∧ r a b c ≤ m ∧
        ∀ d ∈ Z, RightOf a d → 0 < D a c d → 0 < D b c d → r a b c < r a c d
  let Grid := fun Z : Finset Pt =>
    IsGeneralPosition Z ∧ ∀ z ∈ Z, ∀ i, ∃ k : ℤ, z i = k
  ∀ m : ℕ, 7 ≤ m → ∀ Z : Finset Pt, Grid Z → Z.card = 2 ^ (m - 1) + 1 →
    Ranked Z m → ∃ W ⊆ Z, Z.card < 2 * W.card ∧ Ranked W (m - 1)

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R3.H2 := by
  intro small step n hn Z gp grid size
  by_contra bad
  have size' : Z.card = 2 ^ (n - 1 - 1) + 1 := by rwa [Nat.sub_sub]
  exact descent small step (n-1) (by omega) Z ⟨gp,grid⟩ size' (ranks_of_failure gp bad)

end OMA.R_opg_erdos_szekeres_conjecture_R3_H2_R2

