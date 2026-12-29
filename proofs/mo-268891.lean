import OMAStatements.S_mo_268891
import Mathlib

-- Problem: mo-268891
-- Upstream: https://mathoverflow.net/questions/268891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_268891
open OMA.S_mo_268891

instance G (D : DioperadPreLie) : AddCommGroup D.A :=
  letI : Add D.A := ⟨D.add⟩
  letI : Zero D.A := ⟨D.zero⟩
  letI : Neg D.A := ⟨D.neg⟩
  { AddGroup.ofLeftAxioms D.add_assoc D.zero_add fun x => (D.add_comm _ _).trans (D.add_neg x) with
    add_comm := D.add_comm }

instance R (D : DioperadPreLie) : NonUnitalNonAssocRing D.A :=
  { G D with
    mul := D.comp
    left_distrib := D.comp_add_right
    right_distrib := D.comp_add_left
    zero_mul := fun y => (AddMonoidHom.mk' (D.comp · y) (D.comp_add_left · · y)).map_zero
    mul_zero := fun x => (AddMonoidHom.mk' (D.comp x) (D.comp_add_right x)).map_zero }

section
variable (D : DioperadPreLie)

@[simp] theorem hz : D.zero = 0 := rfl
@[simp] theorem hadd (x y : D.A) : D.add x y = x + y := rfl

theorem sA (k : Nat) (x : D.A) : signAct D.neg k x = (-1 : ℤ) ^ k • x := by
  rw [neg_one_pow_eq_ite]; simp only [signAct, Nat.even_iff]; split_ifs <;> simp; rfl

theorem br (p q : Nat) (x y : D.A) : dioBracket D p q x y = x * y - (-1 : ℤ) ^ (p * q) • (y * x) := by
  rw [← sA]; rfl

theorem pl (q r : Nat) (x y z : D.A) (hy : D.isHom q y) (hz : D.isHom r z) :
    x * y * z = x * (y * z) + (-1 : ℤ) ^ (q * r) • (x * z * y - x * (z * y)) := by
  rw [← sA]; exact sub_eq_iff_eq_add'.1 (D.preLie q r x y z hy hz)

theorem jacobi (p q r : Nat) (x y z : D.A) (hx : D.isHom p x) (hy : D.isHom q y) (hz : D.isHom r z) :
    dioBracket D p (q + r) x (dioBracket D q r y z) = dioBracket D (p + q) r (dioBracket D p q x y) z +
      signAct D.neg (p * q) (dioBracket D q (p + r) y (dioBracket D p r x z)) := by
  simp only [br, sA, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pl D q r x y z hy hz,
    pl D p r y x z hx hz, pl D p q z x y hx hy]
  by_cases hp : Even p <;> by_cases hq : Even q <;> by_cases hr : Even r <;>
    simp [neg_one_pow_eq_ite, Nat.even_add, Nat.even_mul, hp, hq, hr] <;> abel

theorem anti (a b : D.A) (ha : D.isHom 1 a) (hb : D.isHom 1 b) (h : dioBracket D 1 1 a b = 0)
    (p : Nat) (x : D.A) (hx : D.isHom p x) :
    mcDiff D a (1 + p) (mcDiff D b p x) + mcDiff D b (1 + p) (mcDiff D a p x) = 0 := by
  have J := jacobi D 1 1 p a b x ha hb hx
  rw [h, show dioBracket D (1 + 1) p 0 x = 0 by simp [br], zero_add] at J
  exact eq_neg_iff_add_eq_zero.1 J

theorem leib (a : D.A) (h1 : D.isHom 1 a) (p q : Nat) (x y : D.A) (hx : D.isHom p x) (hy : D.isHom q y) :
    mcDiff D a (p + q) (dioBracket D p q x y) = dioBracket D (1 + p) q (mcDiff D a p x) y +
      signAct D.neg p (dioBracket D p (1 + q) x (mcDiff D a q y)) := by
  have J := jacobi D 1 p q a x y h1 hx hy
  rwa [Nat.one_mul] at J

theorem hsA (p k : Nat) (x : D.A) (hx : D.isHom p x) : D.isHom p (signAct D.neg k x) := by
  unfold signAct; split_ifs; exacts [hx, D.hom_neg p x hx]

abbrev W : DioperadPreLie where
  A := Matrix (Fin 2) (Fin 2) ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  isHom _ _ := True
  isBiHom _ _ _ := True
  comp := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  two_torsion_free x h := by ext i j; simpa using congr_fun₂ h i j
  hom_zero _ := trivial
  hom_add _ _ _ _ _ := trivial
  hom_neg _ _ _ := trivial
  bihom_to_hom _ _ _ _ := trivial
  comp_add_left := add_mul
  comp_add_right := mul_add
  comp_hom _ _ _ _ _ _ := trivial
  comp_bihom _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  preLie q r x y z _ _ := by simp [signAct, mul_assoc]

end
end OMA.Aux_mo_268891

theorem OMA.solution : type_of% @OMA.S_mo_268891.main := by
  open OMA.S_mo_268891 OMA.Aux_mo_268891 in
  refine ⟨fun D p q x y => ?_, jacobi, fun D a h1 ha => ⟨fun p x hx => D.two_torsion_free _
    (anti D a a h1 h1 (by simp [br, show a * a = 0 from ha]) p x hx), leib D a h1⟩, ?_, ?_⟩
  · change _ = -_
    simp [br, sA, Nat.mul_comm q p, smul_sub, smul_smul, ← mul_pow]
  · intro D mu delta hmu hdel hmm hdd hbr
    have hm1 := D.bihom_to_hom _ _ _ hmu
    have hd1 := D.bihom_to_hom _ _ _ hdel
    have hMC : D.add mu delta * D.add mu delta = 0 := by
      simpa [br, add_mul, mul_add, add_comm, show mu * mu = 0 from hmm, show delta * delta = 0 from hdd] using hbr
    have hα1 : D.isHom 1 (D.add mu delta) := D.hom_add _ _ _ hm1 hd1
    refine ⟨hMC, fun p x hx => ⟨?_, anti D mu delta hm1 hd1 hbr p x hx⟩, fun p q x y hx hy cx cy => ?_, ?_⟩
    · change mcDiff D (mu + delta) p x = _ + _
      simp only [mcDiff, br, add_mul, mul_add, smul_add]; abel
    · unfold IsMcCocycle at *
      rw [leib D _ hα1 p q x y hx hy, cx, cy]
      simp [br, sA]
    · rintro p q x y hx hy cx ⟨u, hu, hq, hdu⟩
      obtain _ | q := q
      · omega
      simp only [Nat.add_sub_cancel] at hu hdu
      refine ⟨signAct D.neg p (dioBracket D p q x u), hsA D (p + q) _ _ (D.hom_add _ _ _ (D.comp_hom p q x u hx hu)
        (D.hom_neg _ _ (hsA D _ _ _ (Nat.add_comm q p ▸ D.comp_hom q p u x hu hx)))), by omega, ?_⟩
      have h := leib D _ hα1 p q x u hx hu
      rw [cx, hdu, Nat.add_comm 1 q] at h
      change mcDiff D _ (p + q) _ = _
      rw [sA, show ∀ c : ℤ, ∀ w, mcDiff D (D.add mu delta) (p + q) (c • w) = c • mcDiff D (D.add mu delta) (p + q) w by
        intro c w; simp only [mcDiff, br, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm c], h]
      simp [br, sA, smul_smul, ← mul_pow]
  · exact ⟨W, !![0,1;0,0], !![0,1;0,0], !![0,0;1,0], !![1,0;0,0], by decide⟩
