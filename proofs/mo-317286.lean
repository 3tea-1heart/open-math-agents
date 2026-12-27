import OMAStatements.S_mo_317286
import Mathlib

open OMA.S_mo_317286
open scoped Pointwise

namespace OMA.P_mo_317286

open Subgroup

def pw (xs : List (Fin 7)) : List (Fin 7 × Bool) := xs.map (·, true)

def base : List (List (Fin 7 × Bool)) :=
  (List.finRange 6).map (fun i => pw [i.castSucc, i.castSucc]) ++
  [pw [6, 6, 6], pw [0, 2, 4], pw [1, 3, 5], commWord 0 1, commWord 2 3, commWord 4 5] ++
  ([0, 1, 2, 3] : List (Fin 7)).map (commWord 6)

def rels : List (List (Fin 7 × Bool)) :=
  base ++ base.flatMap fun w => (w.map Prod.fst).flatMap fun a => (w.map Prod.fst).map (commWord a)

lemma lc : LocallyCommuting rels := by unfold LocallyCommuting; decide +kernel

abbrev G := Presented rels
abbrev g (i : Fin 7) : G := PresentedGroup.of i

lemma er {w : List (Fin 7 × Bool)} (hw : w ∈ rels) : FreeGroup.Lift.aux g w = 1 := by
  calc FreeGroup.Lift.aux g w = FreeGroup.lift g (FreeGroup.mk w) := rfl
    _ = PresentedGroup.mk _ (FreeGroup.mk w) :=
      (FreeGroup.lift_unique (PresentedGroup.mk _) fun _ => rfl).symm
    _ = 1 := PresentedGroup.one_of_mem ⟨w, hw, rfl⟩

lemma cg {a b : Fin 7} (h : commWord a b ∈ rels) : Commute (g a) (g b) :=
  commutatorElement_eq_one_iff_commute.mp <| by
    simpa [FreeGroup.Lift.aux, commWord, commutatorElement_def, mul_assoc] using er h

lemma gi (i : Fin 6) : (g i.castSucc)⁻¹ = g i.castSucc :=
  inv_eq_of_mul_eq_one_right <| by
    simpa [pw, FreeGroup.Lift.aux] using er (List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ <| List.mem_map_of_mem (List.mem_finRange i))

lemma gp {i j k : Fin 6} (h : pw [i.castSucc, j.castSucc, k.castSucc] ∈ base) :
    g k.castSucc = g i.castSucc * g j.castSucc :=
  (gi k).symm.trans (eq_inv_of_mul_eq_one_left <| by
    simpa [pw, FreeGroup.Lift.aux, mul_assoc] using er (List.mem_append_left _ h)).symm

lemma rc {H : Type*} [Group H] {a b : H} (ha : a⁻¹ = a) (hb : b⁻¹ = b) :
    a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
  rw [← mul_assoc a a b, show a * a = 1 by simpa [ha] using inv_mul_cancel a,
    one_mul, mul_inv_rev, hb]

lemma fj {H : Type*} [Group H] {A B : Subgroup H}
    (hA : (A : Set H).Finite) (hB : (B : Set H).Finite) (h : A ≤ normalizer B) :
    ((A ⊔ B : Subgroup H) : Set H).Finite := by
  rw [coe_mul_of_left_le_normalizer_right A B h]; exact hA.mul hB

lemma fp {H : Type*} [Group H] {a b : H} (ha : a⁻¹ = a) (hb : b⁻¹ = b) (hu : (a * b) ^ 4 = 1) :
    (closure ({a, b} : Set H) : Set H).Finite := by
  let A := zpowers a; let U := zpowers (a * b)
  refine (fj
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by rw [pow_two]; simpa [ha] using inv_mul_cancel a⟩).finite_zpowers
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hu⟩).finite_zpowers
    (zpowers_le.mpr <| by
      rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
      change zpowers (a * (a * b) * a⁻¹) = U; rw [rc ha hb, zpowers_inv])).subset ?_
  refine (closure_le _).mpr fun x hx => ?_
  have hma : a ∈ A ⊔ U := (le_sup_left : A ≤ _) (mem_zpowers a)
  rcases hx with rfl | hx
  · exact hma
  · rw [Set.mem_singleton_iff.mp hx]
    simpa using (A ⊔ U).mul_mem ((A ⊔ U).inv_mem hma) ((le_sup_right : U ≤ _) (mem_zpowers (a * b)))

lemma p4 {H : Type*} [Group H] {a b d e : H}
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) (hd : d⁻¹ = d) (he : e⁻¹ = e)
    (hab : Commute a b) (had : Commute a d) (hed : Commute e d) (heb : Commute e b)
    (h : Commute (a * d) (b * e)) : (a * e) ^ 4 = 1 ∧ (d * b) ^ 4 = 1 := by
  have huv : (a * e) * (d * b) = (a * e)⁻¹ * (d * b)⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, ha, hb, hd, he]
    calc (a * e) * (d * b) = (a * d) * (b * e) := by simp only [mul_assoc, (hed.mul_right heb).eq]
      _ = (b * e) * (a * d) := h.eq
      _ = (e * b) * (a * d) := congrArg (· * _) heb.symm.eq
      _ = (e * a) * (b * d) := by rw [mul_assoc e, ← mul_assoc b, hab.symm.eq, mul_assoc, mul_assoc]
  have hu : (a * e) ^ 2 = ((d * b) ^ 2)⁻¹ := by
    calc (a * e) ^ 2 = (a * e) * ((a * e) * (d * b)) * (d * b)⁻¹ := by rw [pow_two]; group
      _ = (a * e) * ((a * e)⁻¹ * (d * b)⁻¹) * (d * b)⁻¹ := by rw [huv]
      _ = ((d * b) ^ 2)⁻¹ := by rw [pow_two, mul_inv_rev]; group
  have hac : Commute a ((a * e) ^ 2) := hu ▸ ((had.mul_right hab).pow_right 2).inv_right
  have hs : ((a * e) ^ 2)⁻¹ = (a * e) ^ 2 := by
    rw [← inv_pow, ← rc ha he, conj_pow, hac.eq, mul_inv_cancel_right]
  have hu4 : (a * e) ^ 4 = 1 := by
    rw [show 4 = 2 + 2 by decide, pow_add]; exact eq_inv_iff_mul_eq_one.mp hs.symm
  exact ⟨hu4, by
    rw [show 4 = 2 + 2 by decide, pow_add, show (d * b) ^ 2 = ((a * e) ^ 2)⁻¹ by rw [hu, inv_inv],
      ← mul_inv_rev, ← pow_add, hu4, inv_one]⟩

lemma finG : Finite G := by
  let A := closure ({g 0, g 3} : Set G)
  let B := closure ({g 2, g 1} : Set G)
  let Z := zpowers (g 6)
  have hab : Commute (g 0) (g 1) := cg (List.mem_append_left _ (by decide))
  have had : Commute (g 0) (g 2) := cg (by decide)
  have hed : Commute (g 3) (g 2) := (cg (a := 2) (b := 3) (List.mem_append_left _ (by decide))).symm
  have heb : Commute (g 3) (g 1) := cg (by decide)
  have h4 : g 4 = g 0 * g 2 := gp (i := 0) (j := 2) (k := 4) (by decide)
  have h5 : g 5 = g 1 * g 3 := gp (i := 1) (j := 3) (k := 5) (by decide)
  obtain ⟨hu, hv⟩ := p4 (gi 0) (gi 1) (gi 2) (gi 3) hab had hed heb
    (show Commute (g 0 * g 2) (g 1 * g 3) by rw [← h4, ← h5]; exact cg (List.mem_append_left _ (by decide)))
  have cp {x y w : G} (hx : Commute w x) (hy : Commute w y) :
      closure ({x, y} : Set G) ≤ centralizer ({w} : Set G) :=
    (closure_le _).mpr fun _ hm => mem_centralizer_iff.mpr fun _ hz =>
      (Set.mem_singleton_iff.mp hz) ▸ by rcases hm with rfl | hm; exact hx.eq; exact Set.mem_singleton_iff.mp hm ▸ hy.eq
  have c6 (i : Fin 7) (h : commWord 6 i ∈ base) : Commute (g 6) (g i) := cg (List.mem_append_left _ h)
  have hAB : A ≤ centralizer (B : Set G) := by
    rw [centralizer_closure]
    exact (closure_le _).mpr fun x hx => mem_centralizer_iff.mpr fun y hy => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact had.symm.eq
      · exact hab.symm.eq
      · exact hed.symm.eq
      · exact heb.symm.eq
  have hZc : Z ≤ centralizer ((A ⊔ B : Subgroup G) : Set G) :=
    zpowers_le.mpr <| mem_centralizer_iff.mpr fun y hy =>
      (mem_centralizer_iff.mp (sup_le
        (cp (c6 0 (by decide)) (c6 3 (by decide)))
        (cp (c6 2 (by decide)) (c6 1 (by decide))) hy) (g 6) rfl).symm
  let T := Z ⊔ (A ⊔ B)
  have hT : (T : Set G).Finite := fj
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, by
      simpa [pw, FreeGroup.Lift.aux, pow_succ, mul_assoc] using
        er (List.mem_append_left _ (show pw [6, 6, 6] ∈ base by decide))⟩).finite_zpowers
    (fj (fp (gi 0) (gi 3) hu) (fp (gi 2) (gi 1) hv) (hAB.trans (centralizer_le_normalizer _)))
    (hZc.trans (centralizer_le_normalizer _))
  have h0 : g 0 ∈ T := (le_sup_left.trans le_sup_right : A ≤ T) (subset_closure (by simp))
  have h3 : g 3 ∈ T := (le_sup_left.trans le_sup_right : A ≤ T) (subset_closure (by simp))
  have h2 : g 2 ∈ T := (le_sup_right.trans le_sup_right : B ≤ T) (subset_closure (by simp))
  have h1 : g 1 ∈ T := (le_sup_right.trans le_sup_right : B ≤ T) (subset_closure (by simp))
  exact Finite.of_finite_univ (hT.subset fun x _ => PresentedGroup.generated_by _ T (fun i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · change g 4 ∈ T; exact h4.symm ▸ T.mul_mem h0 h2
    · change g 5 ∈ T; exact h5.symm ▸ T.mul_mem h1 h3
    · exact (le_sup_left : Z ≤ T) (mem_zpowers _)) x)

def f3 (i : Fin 7) : Multiplicative (ZMod 3) := if i = 6 then Multiplicative.ofAdd 1 else 1
lemma f3_ok : rels.all (fun w => decide (FreeGroup.Lift.aux f3 w = 1)) = true := by decide

def w3 : G →* Multiplicative (ZMod 3) := PresentedGroup.toGroup (f := f3) fun _ hr => by
  obtain ⟨w, hw, rfl⟩ := hr; exact of_decide_eq_true (List.all_eq_true.mp f3_ok w hw)

abbrev s := @Equiv.swap (Fin 8) _
def aP : Equiv.Perm (Fin 8) := s 0 1 * s 2 3 * s 4 5 * s 6 7
def bP : Equiv.Perm (Fin 8) := s 0 2 * s 1 3 * s 4 6 * s 5 7
def dP : Equiv.Perm (Fin 8) := s 2 6 * s 3 7
def eP : Equiv.Perm (Fin 8) := s 1 5 * s 3 7
def f8 (i : Fin 7) : Equiv.Perm (Fin 8) := ![aP, bP, dP, eP, aP * dP, bP * eP, 1] i

lemma f8_ok : rels.all (fun w => (List.finRange 8).all fun i =>
    decide (FreeGroup.Lift.aux f8 w i = i)) = true := by decide +kernel

def w8 : G →* Equiv.Perm (Fin 8) := PresentedGroup.toGroup (f := f8) fun _ hr => by
  obtain ⟨w, hw, rfl⟩ := hr
  exact Equiv.ext fun i => of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp f8_ok w hw) i (List.mem_finRange i))

lemma na : g 0 * g 3 ≠ g 3 * g 0 := fun h => by
  have hm := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) (congrArg w8 h)
  simp only [map_mul, g, w8, PresentedGroup.toGroup.of] at hm
  exact (by decide : (f8 0 * f8 3) 0 ≠ (f8 3 * f8 0) 0) hm

lemma z4 : g 6 ^ 4 ≠ 1 := fun h => by
  have hm := congrArg w3 h
  simp only [map_pow, map_one, g, w3, PresentedGroup.toGroup.of] at hm
  exact (by decide : f3 6 ^ 4 ≠ 1) hm

lemma pauli4 {n : ℕ} (x : Pauli n) : x ^ 4 = 1 := by
  have h2 (t : ZMod 2) : t + t = 0 := by fin_cases t <;> decide
  have hz (f : Fin n → ZMod 2) : f + f = 0 := funext fun i => h2 (f i)
  rw [show 4 = 2 * 2 by decide, pow_mul, pow_two, pow_two]
  change pauliMul (pauliMul x x) (pauliMul x x) = pauliOne n
  simp [pauliMul, pauliOne, hz, h2, dot]

end OMA.P_mo_317286

open OMA.P_mo_317286 in
theorem OMA.solution : type_of% @OMA.S_mo_317286.main :=
  ⟨7, rels, lc, finG, ⟨g 0, g 3, na⟩, fun _ _ ⟨iso⟩ =>
    z4 (iso.injective (by simpa only [map_pow, map_one] using pauli4 (iso (g 6))))⟩
