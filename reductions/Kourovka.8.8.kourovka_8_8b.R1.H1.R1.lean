import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1
import Mathlib

/-!
Use the two integral shears U and V of step four.  Mark their group by
A = UV and B = A^(r+1) U.  The original shears can be recovered from A
and B.  In a word of length at most r with exponent sums i and j, the
two shear sums are i + (r+2)j and i + (r+1)j.  Neither can vanish alone.

The three inputs concern integral traces, simultaneous splitting of
integers, and the split torus in a single finite quotient, respectively.
The prime depends on the whole ball.  The cyclic subgroup in the quotient
is chosen once, before any individual conjugacy witnesses.
-/

namespace OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H1_R1

open Multiplicative

private theorem counts {G : Type} [Group G] (U V : G)
    (L : G → ℤ → ℤ → Prop) (unit : L 1 0 0)
    (up : L U 1 0) (down : L V 0 1)
    (mul : ∀ {x y a b c d}, L x a b → L y c d → L (x * y) (a+c) (b+d))
    (inv : ∀ {x a b}, L x a b → L x⁻¹ (-a) (-b))
    (r : ℕ) (w : List (Fin 2 × Bool)) :
    let e : Fin 2 → G := ![U * V, (U * V) ^ (r + 1) * U]
    ∃ i j : ℤ, |i| ≤ w.length ∧
      L (FreeGroup.lift e (FreeGroup.mk w))
        (i + (r + 2 : ℤ)*j) (i + (r + 1 : ℤ)*j) := by
  have powers (k : ℕ) : L ((U * V)^k) k k := by
    induction k with
    | zero => simpa using unit
    | succ k ih =>
      simpa [pow_succ] using mul ih (mul up down)
  let e : Fin 2 → G := ![U * V, (U * V) ^ (r + 1) * U]
  dsimp only
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => exact ⟨0, 0, by simp, by simpa using unit⟩
  | cons z w ih =>
    obtain ⟨i, j, hi, hx⟩ := ih
    have hz : ∃ u v : ℤ, |u| ≤ 1 ∧
        L (bif z.2 then e z.1 else (e z.1)⁻¹)
          (u + (r + 2 : ℤ)*v) (u + (r + 1 : ℤ)*v) := by
      have hA : L (e 0) 1 1 := by
        simpa [e] using mul up down
      have hB : L (e 1) (r + 2) (r + 1) := by
        simpa [e, add_assoc] using mul (powers (r+1)) up
      obtain ⟨k,b⟩ := z
      fin_cases k <;> cases b
      · exact ⟨-1,0,by decide,by simpa using inv hA⟩
      · exact ⟨1,0,by decide,by simpa using hA⟩
      · exact ⟨0,-1,by decide,by simpa using inv hB⟩
      · exact ⟨0,1,by decide,by simpa using hB⟩
    obtain ⟨u,v,hu,hz'⟩ := hz
    refine ⟨u+i, v+j, ?_, ?_⟩
    · rw [List.length_cons, Nat.cast_succ]
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [List.map_cons, List.prod_cons]
      convert mul hz' hx using 1 <;> ring

private theorem simultaneous (r : ℕ) (i j : ℤ) (bound : |i| ≤ (r : ℤ)) :
    i + (r + 2 : ℤ)*j = 0 ↔ i + (r + 1 : ℤ)*j = 0 := by
  have vanish (m : ℤ) (hm : (r : ℤ) < m) (he : i + m*j = 0) : j = 0 := by
    by_contra hn
    have hpos : 1 ≤ |j| := by have := abs_pos.mpr hn; omega
    have hi' : i = -(m*j) := by linarith
    rw [hi', abs_neg, abs_mul, abs_of_pos (show 0 < m by omega)] at bound
    nlinarith
  constructor <;> intro he <;> have hj := vanish _ (by omega) he <;>
    simpa [hj] using he

private theorem generates {S : Type} [Group S] (upper lower : S) (r : ℕ) {G : Type} [Group G] (ρ : S →* G)
    (h : Subgroup.closure ({ρ upper, ρ lower} : Set G) = ⊤) :
    let marking (r : ℕ) : Fin 2 → S := ![upper * lower, (upper * lower) ^ (r + 1) * upper]
    Function.Surjective (FreeGroup.lift (ρ ∘ marking r)) := by
  intro marking
  let f := FreeGroup.lift (ρ ∘ marking r)
  have ha : ρ (upper * lower) ∈ f.range := by
    refine ⟨FreeGroup.of 0, ?_⟩
    simp [f, marking]
  have hb : ρ ((upper * lower) ^ (r + 1) * upper) ∈ f.range := by
    refine ⟨FreeGroup.of 1, ?_⟩
    simp [f, marking]
  rw [map_mul, map_pow] at hb
  have hu : ρ upper ∈ f.range := by
    simpa only [inv_mul_cancel_left] using
      f.range.mul_mem (f.range.inv_mem (f.range.pow_mem ha (r + 1))) hb
  rw [map_mul] at ha
  have hv : ρ lower ∈ f.range := by
    simpa only [inv_mul_cancel_left] using f.range.mul_mem (f.range.inv_mem hu) ha
  have hle : Subgroup.closure ({ρ upper, ρ lower} : Set G) ≤ f.range := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hu
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hv
  rw [h] at hle
  intro x
  exact hle (Subgroup.mem_top x)

/-- Record signed shear counts in the two extra coordinates.
A nonidentity element with repeated eigenvalue has just one nonzero count. -/
def H1 : Prop :=
  let S := Matrix.SpecialLinearGroup (Fin 2) ℤ
  let U : S := ⟨!![1, 4; 0, 1], by norm_num [Matrix.det_fin_two]⟩
  let V : S := ⟨!![1, 0; 4, 1], by norm_num [Matrix.det_fin_two]⟩
  let disc (x : S) : ℤ := (x.val 0 0 + x.val 1 1) ^ 2 - 4
  let T := Subgroup.closure ({(U, ofAdd (1 : ℤ), ofAdd (0 : ℤ)),
    (V, ofAdd (0 : ℤ), ofAdd (1 : ℤ))} : Set (S × Multiplicative ℤ × Multiplicative ℤ))
  ∀ (x : S) (a b : ℤ), (x, ofAdd a, ofAdd b) ∈ T → disc x = 0 → x ≠ 1 →
    (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)

/-- A single large prime splits a prescribed finite set of nonzero integers. -/
def H2 : Prop :=
  ∀ D : Finset ℤ, 0 ∉ D → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
    ∀ d ∈ D, ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 = (d : ZMod p)

/-- Reduction to the special linear group over the prime field.
The two shears generate the quotient, and the split regular elements
are conjugate into one cyclic subgroup. -/
def H3 : Prop :=
  let S := Matrix.SpecialLinearGroup (Fin 2) ℤ
  let U : S := ⟨!![1, 4; 0, 1], by norm_num [Matrix.det_fin_two]⟩
  let V : S := ⟨!![1, 0; 4, 1], by norm_num [Matrix.det_fin_two]⟩
  let disc (x : S) : ℤ := (x.val 0 0 + x.val 1 1) ^ 2 - 4
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ (G : Type) (_ : Group G) (ρ : S →* G) (a : G),
      (∃ x y : G, x * y ≠ y * x) ∧
      Subgroup.closure ({ρ U, ρ V} : Set G) = ⊤ ∧
      ∀ x : S, (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 = (disc x : ZMod p)) →
        ∃ n : ℤ, IsConj (ρ x) (a ^ n)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H1 := by
  classical
  intro htrace hprime hquot r
  let S := Matrix.SpecialLinearGroup (Fin 2) ℤ
  let U : S := ⟨!![1, 4; 0, 1], by norm_num [Matrix.det_fin_two]⟩
  let V : S := ⟨!![1, 0; 4, 1], by norm_num [Matrix.det_fin_two]⟩
  let disc (x : S) : ℤ := (x.val 0 0 + x.val 1 1) ^ 2 - 4
  let marking (r : ℕ) : Fin 2 → S := ![U * V, (U * V) ^ (r + 1) * U]
  let T := Subgroup.closure ({(U, ofAdd (1 : ℤ), ofAdd (0 : ℤ)),
    (V, ofAdd (0 : ℤ), ofAdd (1 : ℤ))} : Set (S × Multiplicative ℤ × Multiplicative ℤ))
  let L (x : S) (a b : ℤ) := (x, ofAdd a, ofAdd b) ∈ T
  have short (w : List (Fin 2 × Bool)) (hw : w.length ≤ r) :
      let x := FreeGroup.lift (marking r) (FreeGroup.mk w)
      x = 1 ∨ disc x ≠ 0 := by
    have up : L U 1 0 := Subgroup.subset_closure (by simp)
    have down : L V 0 1 := Subgroup.subset_closure (by simp)
    have hm {x y : S} {a b c d : ℤ} (hx : L x a b) (hy : L y c d) :
        L (x*y) (a+c) (b+d) := by
      change (x, ofAdd a, ofAdd b) * (y, ofAdd c, ofAdd d) ∈ T
      exact T.mul_mem hx hy
    have hv {x : S} {a b : ℤ} (hx : L x a b) : L x⁻¹ (-a) (-b) := by
      change (x, ofAdd a, ofAdd b)⁻¹ ∈ T
      exact T.inv_mem hx
    obtain ⟨i,j,hi,hx⟩ := counts U V L T.one_mem up down hm hv r w
    have hs := simultaneous r i j (hi.trans (by exact_mod_cast hw))
    apply or_iff_not_imp_left.mpr
    intro hn hd
    rcases htrace _ _ _ hx hd hn with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact hb (hs.mp ha)
    · exact ha (hs.mpr hb)
  let I := Σ k : Fin (r + 1), Fin k.val → Fin 2 × Bool
  let f := FreeGroup.lift (marking r)
  let delta (i : I) := disc (f (FreeGroup.mk (List.ofFn i.2)))
  let D := (Finset.univ.image delta).erase 0
  obtain ⟨p, hp, hlarge, hs⟩ := hprime D (Finset.notMem_erase _ _)
  obtain ⟨G, inst, ρ, a, hnc, hgen, hc⟩ := hquot p hp hlarge
  let e := ρ ∘ marking r
  have sur : Function.Surjective (FreeGroup.lift e) := generates U V r ρ hgen
  obtain ⟨v, hv⟩ := sur a
  refine ⟨2, G, inst, e, v, sur, hnc, ?_⟩
  have hmap : FreeGroup.lift e = ρ.comp f := by
    apply FreeGroup.ext_hom
    intro i
    simp [e, f]
  intro w hw
  rw [hv, hmap, MonoidHom.comp_apply]
  rcases short w hw with he | hd
  · refine ⟨0, ?_⟩
    change f (FreeGroup.mk w) = 1 at he
    rw [he, map_one, zpow_zero]
  · apply hc
    apply hs
    apply Finset.mem_erase.mpr
    refine ⟨hd, Finset.mem_image.mpr ⟨⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩,
      Finset.mem_univ _, ?_⟩⟩
    simp [delta, disc]

end OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H1_R1
