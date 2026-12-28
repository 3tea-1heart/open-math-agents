import OMAStatements.S_mo_316555
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.S_mo_316555

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Mat (R : Type) := Fin 4 → R

def determinant {R : Type} [CommRing R] (x : Mat R) : R := x 0 * x 3 - x 1 * x 2

def pairing {R : Type} [CommRing R] (u x : Mat R) : R :=
  u 0 * x 3 + x 0 * u 3 - (u 1 * x 2 + x 1 * u 2)

noncomputable def detForm : QuadraticForm ℚ_[2] (Mat ℚ_[2]) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 3) -
    QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 2)

lemma detForm_polar (x y : Mat ℚ_[2]) : QuadraticMap.polar detForm x y = pairing x y := by
  change determinant (x + y) - determinant x - determinant y = pairing x y
  simp only [determinant, pairing, Pi.add_apply]; ring

lemma pairing_nondegenerate {R : Type} [CommRing R] (x : Mat R)
    (h : ∀ y, pairing x y = 0) : x = 0 := by
  funext i; fin_cases i
  · simpa [pairing] using h ![0, 0, 0, 1]
  · simpa [pairing] using h ![0, 0, 1, 0]
  · simpa [pairing] using h ![0, 1, 0, 0]
  · simpa [pairing] using h ![1, 0, 0, 0]

noncomputable def turn : Mat ℚ_[2] ≃ₗ[ℚ_[2]] Mat ℚ_[2] where
  toFun x := ![-x 2, -x 3, x 0, x 1]
  invFun x := ![x 2, x 3, -x 0, -x 1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' a x := by funext i; fin_cases i <;> simp [mul_neg]

def mapE {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Mat R) : Mat S :=
  fun i => f (x i)

noncomputable abbrev embed := mapE (PadicInt.Coe.ringHom (p := 2))
noncomputable abbrev residue := mapE (PadicInt.toZMod (p := 2))

lemma map_det {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Mat R) :
    f (determinant x) = determinant (mapE f x) := by simp [determinant, mapE]

lemma map_pair {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : Mat R) :
    f (pairing x y) = pairing (mapE f x) (mapE f y) := by simp [pairing, mapE]

lemma normalize_dir (u : Mat ℚ_[2]) (hu : u ≠ 0) :
    ∃ (v : Mat ℤ_[2]) (k : Fin 4) (a : ℚ_[2]), v k = 1 ∧ a ≠ 0 ∧ u = a • embed v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖) Finset.univ_nonempty
  have hnorm (i : Fin 4) : ‖u i‖ ≤ ‖u k‖ := hk i (Finset.mem_univ i)
  have hk0 : u k ≠ 0 := fun h => hu (funext fun i => norm_le_zero_iff.mp (by simpa [h] using hnorm i))
  refine ⟨fun i => ⟨u i / u k, by rw [norm_div, div_le_one (norm_pos_iff.mpr hk0)]; exact hnorm i⟩,
    k, u k, Subtype.val_injective (div_self hk0), hk0, ?_⟩
  funext i; change u i = u k * (u i / u k); field_simp

lemma symmetry_smul (u : Mat ℚ_[2]) (hu : detForm u ≠ 0) (a : ℚ_[2]) (ha : a ≠ 0) :
    symmetry detForm (a • u) = symmetry detForm u := by
  funext x i
  simp only [symmetry, QuadraticMap.polar_smul_left, QuadraticMap.map_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

lemma residue_action (u : Mat ℤ_[2]) (k : Fin 4) (hk : u k = 1)
    (hu : detForm (embed u) ≠ 0)
    (h : ∀ x, InLattice x → InLattice (symmetry detForm (embed u) x))
    (x : Mat ℤ_[2]) :
    ∃ (y : Mat ℤ_[2]) (a : ZMod 2),
      embed y = symmetry detForm (embed u) (embed x) ∧
      determinant (residue u) * a = pairing (residue u) (residue x) ∧
      residue y = residue x - a • residue u := by
  let y : Mat ℤ_[2] := fun i => ⟨symmetry detForm (embed u) (embed x) i, h _ (fun j => (x j).2) i⟩
  let a := x k - y k
  have ha : (a : ℚ_[2]) = pairing (embed u) (embed x) / determinant (embed u) := by
    change PadicInt.Coe.ringHom (x k) - symmetry detForm (embed u) (embed x) k = _
    simp [symmetry, detForm_polar, mapE, hk]; rfl
  have h1 : determinant u * a = pairing u x := Subtype.val_injective <| by
    change PadicInt.Coe.ringHom (determinant u * a) = PadicInt.Coe.ringHom (pairing u x)
    rw [map_mul, map_det, map_pair]
    change determinant (embed u) * (a : ℚ_[2]) = pairing (embed u) (embed x)
    rw [ha]; change determinant (embed u) ≠ 0 at hu; field_simp
  have h2 (i : Fin 4) : y i = x i - a * u i := Subtype.val_injective <| by
    change symmetry detForm (embed u) (embed x) i =
      PadicInt.Coe.ringHom (x i) - (a : ℚ_[2]) * PadicInt.Coe.ringHom (u i)
    simp [symmetry, detForm_polar, ha, mapE]; left; rfl
  refine ⟨y, PadicInt.toZMod a, rfl, ?_, funext fun i => ?_⟩
  · simpa only [map_mul, map_det, map_pair] using congrArg (PadicInt.toZMod (p := 2)) h1
  · simpa [mapE] using congrArg (PadicInt.toZMod (p := 2)) (h2 i)

def evenM (x : Mat (ZMod 2)) : Prop :=
  determinant x = 1 ∧ x 1 = x 2 ∧ x 0 + x 3 = x 1

lemma fin_even :
    ∀ (u x : Mat (ZMod 2)) (a : ZMod 2), determinant u ≠ 0 →
      determinant u * a = pairing u x → evenM x → evenM (x - a • u) := by
  unfold evenM determinant pairing; decide

lemma sym_even (u : Mat ℚ_[2]) (hu : detForm u ≠ 0)
    (h : ∀ x, InLattice x → InLattice (symmetry detForm u x))
    (x : Mat ℤ_[2]) (hx : evenM (residue x)) :
    ∃ y : Mat ℤ_[2], embed y = symmetry detForm u (embed x) ∧ evenM (residue y) := by
  obtain ⟨v, k, a, hk, ha, he⟩ := normalize_dir u (fun hz => hu (by simp [hz]))
  have hv : detForm (embed v) ≠ 0 := fun hz => hu (by rw [he, QuadraticMap.map_smul, hz, smul_zero])
  rw [he, symmetry_smul _ hv a ha] at h ⊢
  obtain ⟨y, b, hy, hb, hr⟩ := residue_action v k hk hv h x
  have hdet : determinant (residue v) ≠ 0 := fun hz => by
    have hp : ∀ z, pairing (residue v) z = 0 := fun z => by
      have hs : Function.Surjective (PadicInt.toZMod (p := 2)) := ZMod.ringHom_surjective _
      obtain ⟨_, c, _, hc, _⟩ := residue_action v k hk hv h (fun i => (hs (z i)).choose)
      have hfz : residue (fun i => (hs (z i)).choose) = z := funext fun i => (hs (z i)).choose_spec
      simpa [hz, hfz] using hc.symm
    have hvk := congrFun (pairing_nondegenerate (residue v) hp) k
    simp [mapE, hk] at hvk
  exact ⟨y, hy, hr ▸ fin_even _ _ b hdet hb hx⟩

lemma prod_even (ds : List (Mat ℚ_[2]))
    (h : ∀ u ∈ ds, detForm u ≠ 0 ∧ ∀ x, InLattice (symmetry detForm u x) ↔ InLattice x)
    (x : Mat ℤ_[2]) (hx : evenM (residue x)) :
    ∃ y : Mat ℤ_[2], embed y = ds.foldr (symmetry detForm) (embed x) ∧ evenM (residue y) := by
  induction ds with
  | nil => exact ⟨x, rfl, hx⟩
  | cons u rest ih =>
    obtain ⟨z, hz, hzE⟩ := ih fun v hv => h v (List.mem_cons_of_mem u hv)
    obtain ⟨hu, hp⟩ := h u List.mem_cons_self
    obtain ⟨y, hy, hyE⟩ := sym_even u hu (fun v hv => (hp v).mpr hv) z hzE
    exact ⟨y, by rw [List.foldr_cons, ← hz, hy], hyE⟩

end OMA.S_mo_316555

open OMA.S_mo_316555 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316555.main) := by
  intro h
  obtain ⟨ds, _, hint, hprod⟩ := h ℚ_[2] Padic.norm_p_lt_one 4 detForm
    (fun x hx => pairing_nondegenerate x fun y => detForm_polar x y ▸ hx y)
    turn
    (fun x => by change determinant (turn x) = determinant x; simp [turn, determinant]; ring)
    (fun x => by
      have h1 (i : Fin 4) : ‖turn x i‖ ≤ 1 ↔ ‖x (i + 2)‖ ≤ 1 := by fin_cases i <;> simp [turn]
      have h2 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
      exact ⟨fun hx i => by simpa [h1, h2] using hx (i + 2),
        fun hx i => (h1 i).mpr (hx (i + 2))⟩)
  let idM : Mat ℤ_[2] := ![1, 0, 0, 1]
  have hidE : evenM (residue idM) := by
    have : residue idM = ![1, 0, 0, 1] := by funext i; fin_cases i <;> simp [mapE, idM]
    rw [this]; unfold evenM determinant; decide
  obtain ⟨y, hy, hyE⟩ := prod_even ds hint idM hidE
  have hye0 : y = ![0, -1, 1, 0] := funext fun i => Subtype.val_injective <| by
    have hval : (y i : ℚ_[2]) = turn (embed idM) i :=
      congrFun (hy.trans (hprod (embed idM)).symm) i
    fin_cases i <;> simpa [turn, mapE, idM] using hval
  have hye : residue y = ![0, 1, 1, 0] := by
    rw [hye0]; funext i; fin_cases i <;> simp [mapE]
  rw [hye] at hyE
  exact (by unfold evenM determinant; decide : ¬ evenM ![0, 1, 1, 0]) hyE
